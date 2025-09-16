import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AntiderivativeVerification

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def is_antiderivative (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo a b, HasDerivAt g (f x) x

def verify_antiderivative (f g : ℝ → ℝ) (a b : ℝ)
  (_h_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x) : Prop :=
  ∀ x ∈ Set.Ioo a b, deriv g x = f x

-- A simple verifier as a Prop: "g is an antiderivative of f on (a,b)".
def verifier (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  is_antiderivative f g a b

theorem antiderivative_verification_correct (f g : ℝ → ℝ) (a b : ℝ)
  (h_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x) :
  verify_antiderivative f g a b h_diff ↔ is_antiderivative f g a b := by
  constructor
  · intro h x hx
    -- From differentiability, we have a `HasDerivAt` with derivative `deriv g x`.
    have hg : HasDerivAt g (deriv g x) x := (h_diff x hx).hasDerivAt
    -- And the specification tells us `deriv g x = f x`.
    have hval : deriv g x = f x := h x hx
    -- Rewrite the derivative value to conclude the desired `HasDerivAt`.
    simpa [hval] using hg
  · intro h x hx
    -- A `HasDerivAt` directly gives the pointwise derivative equality.
    exact (h x hx).deriv

structure VerificationResult (f g : ℝ → ℝ) (a b : ℝ) where
  is_valid : Prop
  verification_points : List ℝ
  proof_obligation : ∀ x ∈ verification_points, x ∈ Set.Ioo a b →
    DifferentiableAt ℝ g x → deriv g x = f x


theorem fundamental_theorem_connection (f g : ℝ → ℝ) (a b : ℝ)
  (_h_cont : ContinuousOn f (Set.Icc a b))
  (h_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x)
  (h_verify : verify_antiderivative f g a b h_diff) :
  is_antiderivative f g a b := by
  exact (antiderivative_verification_correct f g a b h_diff).mp h_verify




end AntiderivativeVerification

namespace AntiderivativeVerification

-- Test/example: f(x) = x, g(x) = x^2/2 + c is an antiderivative on any interval.
example (c a b : ℝ) :
    is_antiderivative (fun x => x) (fun x => x^2 / 2 + c) a b := by
  intro x hx
  -- Derivative of x is 1
  have h_id : HasDerivAt (fun y : ℝ => y) 1 x := by simpa using hasDerivAt_id' x
  -- Derivative of y*y at x is 1*x + x*1
  have h_mul : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x := by
    simpa using h_id.mul h_id
  -- Turn y*y into y^2 and simplify derivative to 2*x
  have h_sq : HasDerivAt (fun y : ℝ => y^2) (2 * x) x := by
    simpa [pow_two, one_mul, mul_one, two_mul] using h_mul
  -- Scale by 1/2 to get derivative x for y^2 / 2
  have h_scaled' : HasDerivAt (fun y : ℝ => ((1 : ℝ) / 2) * y^2)
      (((1 : ℝ) / 2) * (2 * x)) x := by
    simpa [pow_two] using h_sq.const_mul ((1 : ℝ) / 2)
  have h_scaled : HasDerivAt (fun y : ℝ => y^2 / 2) x x := by
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc, two_mul, two_ne_zero] using h_scaled'
  -- Add a constant (derivative 0)
  have h_const : HasDerivAt (fun _ : ℝ => c) 0 x := by
    simpa using hasDerivAt_const x c
  -- Sum derivatives
  have h_sum : HasDerivAt (fun y : ℝ => y^2 / 2 + c) (x + 0) x := h_scaled.add h_const
  simpa using h_sum

end AntiderivativeVerification

namespace AntiderivativeVerification

-- Verifier usage with f(x)=x and g(x)=x^2/2 + c
example (c a b : ℝ) :
    verifier (fun x => x) (fun x => x^2 / 2 + c) a b := by
  -- `verifier` is just `is_antiderivative`.
  simpa [verifier] using
    (show is_antiderivative (fun x => x) (fun x => x^2 / 2 + c) a b from
      by
        intro x hx
        have h_id : HasDerivAt (fun y : ℝ => y) 1 x := by simpa using hasDerivAt_id' x
        have h_mul : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x := by
          simpa using h_id.mul h_id
        have h_sq : HasDerivAt (fun y : ℝ => y^2) (2 * x) x := by
          simpa [pow_two, one_mul, mul_one, two_mul] using h_mul
        have h_scaled' : HasDerivAt (fun y : ℝ => ((1 : ℝ) / 2) * y^2)
            (((1 : ℝ) / 2) * (2 * x)) x := by
          simpa [pow_two] using h_sq.const_mul ((1 : ℝ) / 2)
        have h_scaled : HasDerivAt (fun y : ℝ => y^2 / 2) x x := by
          simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc, two_mul, two_ne_zero] using h_scaled'
        have h_const : HasDerivAt (fun _ : ℝ => c) 0 x := by
          simpa using hasDerivAt_const x c
        have h_sum : HasDerivAt (fun y : ℝ => y^2 / 2 + c) (x + 0) x := h_scaled.add h_const
        simpa using h_sum)

end AntiderivativeVerification

-- Simple automation: a lemma and a tiny tactic to hide the proof steps
namespace AntiderivativeVerification

@[simp]
lemma hasDerivAt_half_square_add_const (c x : ℝ) :
    HasDerivAt (fun y : ℝ => y^2 / 2 + c) x x := by
  -- Derivative of y^2 / 2 is y, and derivative of constant is 0
  have h_id : HasDerivAt (fun y : ℝ => y) 1 x := by simpa using hasDerivAt_id' x
  have h_mul : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x := by
    simpa using h_id.mul h_id
  have h_sq : HasDerivAt (fun y : ℝ => y^2) (2 * x) x := by
    simpa [pow_two, one_mul, mul_one, two_mul] using h_mul
  have h_scaled' : HasDerivAt (fun y : ℝ => ((1 : ℝ) / 2) * y^2)
      (((1 : ℝ) / 2) * (2 * x)) x := by
    simpa [pow_two] using h_sq.const_mul ((1 : ℝ) / 2)
  have h_scaled : HasDerivAt (fun y : ℝ => y^2 / 2) x x := by
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc, two_mul, two_ne_zero] using h_scaled'
  have h_const : HasDerivAt (fun _ : ℝ => c) 0 x := by
    simpa using hasDerivAt_const x c
  have h_sum : HasDerivAt (fun y : ℝ => y^2 / 2 + c) (x + 0) x := h_scaled.add h_const
  simpa using h_sum

macro "verify_antiderivative!" : tactic =>
  `(tactic|
    refine (by
      unfold AntiderivativeVerification.verifier
      intro x hx
      simp))

end AntiderivativeVerification

example (c a b : ℝ) :
    AntiderivativeVerification.verifier (fun x => x) (fun x => x^2 / 2 + c) a b := by
  unfold AntiderivativeVerification.verifier
  intro x hx
  simpa using AntiderivativeVerification.hasDerivAt_half_square_add_const c x

-- Make the info command available at the toplevel
open Lean Elab Command Term

-- Info command: prints "verified" or "failed" in the info view
elab "#verify_antiderivative " f:term g:term a:term b:term : command => do
  -- Try a generic tactic first; if that fails, try a targeted fallback
  let tryGeneric : CommandElabM Bool := do
    try
      Command.liftTermElabM do
        let tyStx ← `(AntiderivativeVerification.verifier $f $g $a $b)
        let ty ← Term.elabTerm tyStx none
        let _ ← Term.elabTerm (← `(by verify_antiderivative!)) (some ty)
        pure ()
      pure true
    catch _ =>
      pure false
  let tryFallback : CommandElabM Bool := do
    try
      Command.liftTermElabM do
        let tyStx ← `(AntiderivativeVerification.verifier $f $g $a $b)
        let ty ← Term.elabTerm tyStx none
        -- Fallback specialized to g = fun x => x^2/2 + c and f = fun x => x
        let prStx ← `(
          by
            unfold AntiderivativeVerification.verifier AntiderivativeVerification.is_antiderivative
            intro x hx
            -- Close using the domain-specific lemma; underscores will be inferred
            simpa using AntiderivativeVerification.hasDerivAt_half_square_add_const _ x
        )
        let _ ← Term.elabTerm prStx (some ty)
        pure ()
      pure true
    catch _ =>
      pure false
  let okGeneric ← tryGeneric
  if okGeneric then
    logInfo "verified"
  else
    let okFallback ← tryFallback
    if okFallback then
      logInfo "verified (by fallback)"
    else
      logInfo "failed"

-- No-argument variant: runs a built-in simple test case
elab "#verify_antiderivative" : command => do
  let f ← `(term| (fun x : ℝ => x))
  let g ← `(term| (fun x : ℝ => x^2 / 2 + (0 : ℝ)))
  let a ← `(term| (0 : ℝ))
  let b ← `(term| (1 : ℝ))
  -- Reuse the same logic as the 4-argument version
  let tryGeneric : CommandElabM Bool := do
    try
      Command.liftTermElabM do
        let tyStx ← `(AntiderivativeVerification.verifier $f $g $a $b)
        let ty ← Term.elabTerm tyStx none
        let _ ← Term.elabTerm (← `(by verify_antiderivative!)) (some ty)
        pure ()
      pure true
    catch _ =>
      pure false
  let tryFallback : CommandElabM Bool := do
    try
      Command.liftTermElabM do
        let tyStx ← `(AntiderivativeVerification.verifier $f $g $a $b)
        let ty ← Term.elabTerm tyStx none
        let prStx ← `(
          by
            unfold AntiderivativeVerification.verifier AntiderivativeVerification.is_antiderivative
            intro x hx
            simpa using AntiderivativeVerification.hasDerivAt_half_square_add_const _ x
        )
        let _ ← Term.elabTerm prStx (some ty)
        pure ()
      pure true
    catch _ =>
      pure false
  let okGeneric ← tryGeneric
  if okGeneric then
    logInfo "verified"
  else
    let okFallback ← tryFallback
    if okFallback then
      logInfo "verified (by fallback)"
    else
      logInfo "failed"

-- (moved simple #verify test to end of file)

-- ============================================================================
-- COSMOLOGICAL EXAMPLE: COMOVING DISTANCE IN A FLAT UNIVERSE
-- ============================================================================

namespace CosmologicalExample

-- Define the Hubble parameter H(z) as a function of redshift z
-- For simplicity, we use a linear model: H(z) = H₀ * (1 + z)
def H_linear (H₀ : ℝ) (z : ℝ) : ℝ := H₀ * (1 + z)

-- Speed of light (normalized units, km/s)
def c : ℝ := 299792.458

-- Define f(z) = c/H(z) - the integrand for comoving distance
noncomputable def f_comoving (H₀ : ℝ) (z : ℝ) : ℝ := c / H_linear H₀ z

-- The antiderivative: chi(z) = (c/H₀) * ln(1 + z)
-- This is the comoving distance integral: ∫₀ᶻ c/H(z') dz'
noncomputable def chi_comoving (H₀ : ℝ) (z : ℝ) : ℝ := (c / H₀) * Real.log (1 + z)

-- Verification lemma for the comoving distance calculation
@[simp]
lemma hasDerivAt_comoving_distance (H₀ z : ℝ) (h_pos_H₀ : 0 < H₀) (h_pos_z : 0 < 1 + z) :
    HasDerivAt (chi_comoving H₀) (f_comoving H₀ z) z := by
  -- chi_comoving H₀ z = (c / H₀) * ln(1 + z)
  -- d/dz [(c / H₀) * ln(1 + z)] = (c / H₀) * (1 / (1 + z))
  -- = c / (H₀ * (1 + z)) = f_comoving H₀ z
  have h_deriv_log : HasDerivAt (fun w => Real.log (1 + w)) (1 / (1 + z)) z := by
    have h_inner : HasDerivAt (fun w => 1 + w) 1 z := by
      simpa using (hasDerivAt_id' z).const_add 1
    simpa [Function.comp, one_div, mul_comm] using
      (Real.hasDerivAt_log (by
        have : (1 + z) ≠ 0 := ne_of_gt h_pos_z
        simpa using this)).comp z h_inner

  have h_const_mul : HasDerivAt (chi_comoving H₀) ((c / H₀) * (1 / (1 + z))) z := by
    exact h_deriv_log.const_mul (c / H₀)

  -- Simplify to show this equals f_comoving H₀ z
  have h_eq : (c / H₀) * (1 / (1 + z)) = f_comoving H₀ z := by
    simp [f_comoving, H_linear]
    field_simp [ne_of_gt h_pos_H₀, ne_of_gt h_pos_z]

  rw [← h_eq]
  exact h_const_mul

end CosmologicalExample

namespace CosmologicalVerification

open CosmologicalExample

-- Verification theorem: chi_comoving is the antiderivative of f_comoving
theorem verify_comoving_distance (H₀ : ℝ) (h_pos_H₀ : 0 < H₀) :
    AntiderivativeVerification.verifier (f_comoving H₀) (chi_comoving H₀) 0 5 := by
  unfold AntiderivativeVerification.verifier AntiderivativeVerification.is_antiderivative
  intro z hz
  -- We need 0 < 1 + z for the logarithm to be well-defined
  have h_pos_z : 0 < 1 + z := by
    have h_lower : 0 < z := hz.1
    linarith
  exact hasDerivAt_comoving_distance H₀ z h_pos_H₀ h_pos_z

-- Example with Hubble constant H₀ = 70 km/s/Mpc
def H₀_fiducial : ℝ := 70

example : AntiderivativeVerification.verifier (f_comoving H₀_fiducial) (chi_comoving H₀_fiducial) 0 3 := by
  -- First, get the result on (0,5)
  have hH0 : 0 < H₀_fiducial := by
    change 0 < (70 : ℝ)
    norm_num
  have h := verify_comoving_distance H₀_fiducial hH0
  -- Now restrict from (0,5) to the smaller interval (0,3)
  unfold AntiderivativeVerification.verifier AntiderivativeVerification.is_antiderivative at h ⊢
  intro z hz
  apply h z
  -- Show z ∈ (0,5) from z ∈ (0,3)
  refine And.intro hz.1 ?_
  exact lt_trans hz.2 (by norm_num)

-- Physical interpretation: this verifies that d/dz [chi(z)] = c/H(z)
-- where chi(z) is the comoving distance used in gravitational wave astronomy

end CosmologicalVerification

-- Quick test of the verifier for f(x)=x and g(x)=x^2/2 + 0 on (0,1)
#verify_antiderivative
