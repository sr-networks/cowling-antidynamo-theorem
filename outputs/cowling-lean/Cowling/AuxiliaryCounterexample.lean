module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The growing auxiliary profile

This file proves the scalar growth counterexample used in the proof audit.
The profile starts at one and satisfies the differential equation
`P'(t) = 4 * α * P(t)`. When `α > 0`, it exceeds every real upper bound at
a nonnegative time.

The quadratic radial diffusivity and its actual derivative are also checked.
The quotient of that derivative by the radius has the explicit smooth extension
`2 * α`, and twice this quotient is the growth coefficient. The profile has
zero spatial Fréchet derivative in every normed real vector space.

Identifying these ingredients with a full spatial divergence operator and a
particular conductor geometry remains a separate obligation.
-/

namespace Cowling

/-- The auxiliary profile is the real function `t ↦ exp (4 * α * t)`. -/
noncomputable def auxiliaryProfile (α t : ℝ) : ℝ :=
  Real.exp (4 * α * t)

/-- The auxiliary profile has the required derivative at every real time. -/
theorem auxiliaryProfile_hasDerivAt (α t : ℝ) :
    HasDerivAt (auxiliaryProfile α)
      (4 * α * auxiliaryProfile α t) t := by
  have hlinear : HasDerivAt (fun s : ℝ => 4 * α * s) (4 * α) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * α)
  change HasDerivAt (fun s : ℝ => Real.exp (4 * α * s))
    (4 * α * Real.exp (4 * α * t)) t
  simpa only [mul_comm] using hlinear.exp

/-- The ordinary time derivative equals the growth coefficient times the profile. -/
theorem auxiliaryProfile_deriv (α t : ℝ) :
    deriv (auxiliaryProfile α) t = 4 * α * auxiliaryProfile α t :=
  (auxiliaryProfile_hasDerivAt α t).deriv

/-- The auxiliary profile takes the initial value one. -/
@[simp] theorem auxiliaryProfile_zero (α : ℝ) : auxiliaryProfile α 0 = 1 := by
  simp [auxiliaryProfile]

/-- The auxiliary profile is strictly positive at every real time. -/
theorem auxiliaryProfile_pos (α t : ℝ) : 0 < auxiliaryProfile α t := by
  exact Real.exp_pos _

/-- A positive growth parameter makes the profile strictly increasing. -/
theorem auxiliaryProfile_strictMono {α : ℝ} (hα : 0 < α) :
    StrictMono (auxiliaryProfile α) := by
  intro s t hst
  change Real.exp (4 * α * s) < Real.exp (4 * α * t)
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_left hst (by positivity)

/-- At nonnegative times, a positive-parameter profile is at least one. -/
theorem one_le_auxiliaryProfile {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    1 ≤ auxiliaryProfile α t := by
  change 1 ≤ Real.exp (4 * α * t)
  apply Real.one_le_exp
  exact mul_nonneg (by positivity) ht

/-- The profile exceeds any proposed upper bound at a nonnegative time. -/
theorem auxiliaryProfile_exceeds {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ C < auxiliaryProfile α t := by
  have hden : 0 < 4 * α := by positivity
  have hnum : 0 < max C 0 + 1 := by
    have hmax : 0 ≤ max C 0 := le_max_right C 0
    linarith
  have harg :
      4 * α * ((max C 0 + 1) / (4 * α)) = max C 0 + 1 := by
    field_simp [ne_of_gt hden]
  refine ⟨(max C 0 + 1) / (4 * α), (div_pos hnum hden).le, ?_⟩
  change C < Real.exp (4 * α * ((max C 0 + 1) / (4 * α)))
  rw [harg]
  calc
    C < (max C 0 + 1) + 1 := by
      have hmax : C ≤ max C 0 := le_max_left C 0
      linarith
    _ ≤ Real.exp (max C 0 + 1) := Real.add_one_le_exp _

/-- No real constant bounds the positive-parameter profile for all future times. -/
theorem auxiliaryProfile_no_uniform_upper_bound {α : ℝ} (hα : 0 < α) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → auxiliaryProfile α t ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨t, ht, hCt⟩ := auxiliaryProfile_exceeds hα C
  exact (not_le_of_gt hCt) (hC t ht)

/-- A spatially constant auxiliary profile has zero Fréchet derivative in space. -/
theorem auxiliaryProfile_hasFDerivAt_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α t : ℝ) (x : E) :
    HasFDerivAt (fun _ : E => auxiliaryProfile α t) (0 : E →L[ℝ] ℝ) x := by
  simpa using hasFDerivAt_const (𝕜 := ℝ) (auxiliaryProfile α t) x

/-- Every spatial directional derivative vanishes, including any normal derivative. -/
theorem auxiliaryProfile_spatial_derivative_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α t : ℝ) (x n : E) :
    (fderiv ℝ (fun _ : E => auxiliaryProfile α t) x) n = 0 := by
  rw [(auxiliaryProfile_hasFDerivAt_const α t x).fderiv]
  rfl

/-- The radial diffusivity is the quadratic function `ρ ↦ η₀ + α * ρ²`. -/
noncomputable def radialDiffusivity (η₀ α ρ : ℝ) : ℝ :=
  η₀ + α * ρ ^ 2

/-- The quadratic radial diffusivity has derivative `2 * α * ρ`. -/
theorem radialDiffusivity_hasDerivAt (η₀ α ρ : ℝ) :
    HasDerivAt (radialDiffusivity η₀ α) (2 * α * ρ) ρ := by
  have hsquare : HasDerivAt (fun s : ℝ => s ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  change HasDerivAt (fun s : ℝ => η₀ + α * s ^ 2) (2 * α * ρ) ρ
  convert (hsquare.const_mul α).const_add η₀ using 1
  ring

/-- The ordinary radial derivative has the same explicit value. -/
theorem radialDiffusivity_deriv (η₀ α ρ : ℝ) :
    deriv (radialDiffusivity η₀ α) ρ = 2 * α * ρ :=
  (radialDiffusivity_hasDerivAt η₀ α ρ).deriv

/-- This constant function extends the radial derivative quotient to the axis. -/
noncomputable def radialDerivativeRatio (α _ρ : ℝ) : ℝ :=
  2 * α

/-- Away from the axis, the extension equals the actual radial derivative quotient. -/
theorem radialDerivativeRatio_agrees (η₀ α ρ : ℝ) (hρ : ρ ≠ 0) :
    deriv (radialDiffusivity η₀ α) ρ / ρ = radialDerivativeRatio α ρ := by
  rw [radialDiffusivity_deriv]
  dsimp [radialDerivativeRatio]
  field_simp [hρ]

/-- At the axis, the extended quotient has the explicit value `2 * α`. -/
@[simp] theorem radialDerivativeRatio_zero (α : ℝ) :
    radialDerivativeRatio α 0 = 2 * α := rfl

/-- The explicit axis extension is smooth on the whole real line. -/
theorem radialDerivativeRatio_contDiff (α : ℝ) :
    ContDiff ℝ ⊤ (radialDerivativeRatio α) := by
  exact contDiff_const

/-- Twice the radial derivative quotient is the profile's growth coefficient. -/
theorem radial_reaction_coefficient (η₀ α ρ : ℝ) (hρ : ρ ≠ 0) :
    2 * (deriv (radialDiffusivity η₀ α) ρ / ρ) = 4 * α := by
  rw [radialDerivativeRatio_agrees η₀ α ρ hρ]
  dsimp [radialDerivativeRatio]
  ring

/-- The profile's actual time derivative equals the radial reaction term off the axis. -/
theorem auxiliaryProfile_timeDerivative_eq_radialReaction
    (η₀ α t ρ : ℝ) (hρ : ρ ≠ 0) :
    deriv (auxiliaryProfile α) t =
      2 * (deriv (radialDiffusivity η₀ α) ρ / ρ) * auxiliaryProfile α t := by
  rw [auxiliaryProfile_deriv, radial_reaction_coefficient η₀ α ρ hρ]

/-- The same reaction equation holds everywhere with the explicit axis extension. -/
theorem auxiliaryProfile_timeDerivative_eq_extendedReaction (α t ρ : ℝ) :
    deriv (auxiliaryProfile α) t =
      2 * radialDerivativeRatio α ρ * auxiliaryProfile α t := by
  rw [auxiliaryProfile_deriv]
  dsimp [radialDerivativeRatio]
  ring

/-- Positive base diffusivity and a nonnegative quadratic coefficient give positivity. -/
theorem radialDiffusivity_pos {η₀ α : ℝ}
    (hη₀ : 0 < η₀) (hα : 0 ≤ α) (ρ : ℝ) :
    0 < radialDiffusivity η₀ α ρ := by
  exact add_pos_of_pos_of_nonneg hη₀ (mul_nonneg hα (sq_nonneg ρ))

/-- The base diffusivity is a uniform lower bound for a nonnegative quadratic term. -/
theorem le_radialDiffusivity {η₀ α : ℝ} (hα : 0 ≤ α) (ρ : ℝ) :
    η₀ ≤ radialDiffusivity η₀ α ρ := by
  exact le_add_of_nonneg_right (mul_nonneg hα (sq_nonneg ρ))

/-- A radial square bound gives a uniform upper bound for the diffusivity. -/
theorem radialDiffusivity_le_of_sq_le {η₀ α ρ R : ℝ}
    (hα : 0 ≤ α) (hρ : ρ ^ 2 ≤ R ^ 2) :
    radialDiffusivity η₀ α ρ ≤ η₀ + α * R ^ 2 := by
  dsimp [radialDiffusivity]
  linarith [mul_le_mul_of_nonneg_left hρ hα]

end Cowling
