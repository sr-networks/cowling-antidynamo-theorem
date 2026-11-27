import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# The growing auxiliary profile

This file proves the scalar growth counterexample used in the proof audit.
The profile starts at one and satisfies the differential equation
`P'(t) = 4 * α * P(t)`. When `α > 0`, it exceeds every real upper bound at
a nonnegative time.

This file does not identify an abstract scalar equation with a particular
spatial differential operator. That identification is a separate obligation.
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
  simpa [auxiliaryProfile, mul_comm] using hlinear.exp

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
    field_simp [ne_of_gt hden] <;> ring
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
  simpa using hasFDerivAt_const x (auxiliaryProfile α t)

end Cowling
