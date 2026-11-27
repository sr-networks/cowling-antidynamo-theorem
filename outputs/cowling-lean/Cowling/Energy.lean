module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
This module formalizes the real-variable energy reduction in the poloidal
argument. The quantities in the hypotheses are real numbers, so these lemmas
do not assert that a particular partial differential equation supplies them.

In the intended application, `D` is the total Dirichlet energy of the lifted
poloidal scalar, `U` is its squared interior L² norm, and `Q` is the squared
interior L² norm of its Laplacian. The parameter `η` is a positive diffusivity
lower bound, and `lam` is the positive constant in the restricted Sobolev estimate.
The quantity `Ddot` is supplied by a separate differentiation argument. The
analytic derivation of these quantities and inequalities is outside this module.
-/

namespace Cowling.Energy

/-- A nonnegative Cauchy--Schwarz bound can be squared without changing it. -/
theorem square_le_of_le_sqrt {D U Q : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (h : D ≤ Real.sqrt (U * Q)) : D ^ 2 ≤ U * Q := by
  have hp : 0 ≤ (Real.sqrt (U * Q) - D) * (Real.sqrt (U * Q) + D) :=
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg (Real.sqrt_nonneg _) hD)
  nlinarith [Real.sq_sqrt (mul_nonneg hU hQ)]

/-- A quadratic energy bound implies the weighted Young estimate. -/
theorem young_of_square_le {D U Q ε : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hε : 0 < ε) (hquad : D ^ 2 ≤ U * Q) :
    D ≤ ε * Q + U / (4 * ε) := by
  by_cases hzero : Q = 0
  · have hquad0 : D ^ 2 ≤ 0 := by simpa [hzero] using hquad
    have hDzero : D = 0 := by nlinarith
    subst D
    subst Q
    positivity
  · have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hzero)
    have hcross : Q * (4 * ε * D) ≤ Q * (4 * ε ^ 2 * Q + U) := by
      nlinarith [sq_nonneg (2 * ε * Q - D)]
    have hcancel : 4 * ε * D ≤ 4 * ε ^ 2 * Q + U :=
      (mul_le_mul_iff_right₀ hQpos).mp hcross
    apply (mul_le_mul_iff_left₀ (show 0 < 4 * ε by positivity)).mp
    calc
      D * (4 * ε) ≤ 4 * ε ^ 2 * Q + U := by nlinarith [hcancel]
      _ = (ε * Q + U / (4 * ε)) * (4 * ε) := by
        field_simp [ne_of_gt hε]

/-- The Sobolev and Cauchy--Schwarz bounds give spectral coercivity. -/
theorem spectral_coercivity {D U Q lam : ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hlam : 0 < lam)
    (hquad : D ^ 2 ≤ U * Q) (hSob : lam * U ≤ D) : lam * D ≤ Q := by
  by_cases hzero : D = 0
  · simpa [hzero] using hQ
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hzero)
    have hp : D * (lam * D) ≤ D * Q := by
      calc
        D * (lam * D) = lam * D ^ 2 := by ring
        _ ≤ lam * (U * Q) := mul_le_mul_of_nonneg_left hquad hlam.le
        _ = (lam * U) * Q := by ring
        _ ≤ D * Q := mul_le_mul_of_nonneg_right hSob hQ
    exact (mul_le_mul_iff_right₀ hDpos).mp hp

/-- This is the same coercivity statement with the usual divided Sobolev bound. -/
theorem spectral_coercivity_of_div {D U Q lam : ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hlam : 0 < lam)
    (hquad : D ^ 2 ≤ U * Q) (hSob : U ≤ D / lam) : lam * D ≤ Q := by
  apply spectral_coercivity hD hQ hlam hquad
  have hm : U * lam ≤ D := (le_div_iff₀ hlam).mp hSob
  nlinarith

/-- The lower-order energy term has an explicit absorbable coefficient. -/
theorem absorb_lower_order {D U Q η C₁ : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hquad : D ^ 2 ≤ U * Q) :
    C₁ * D ≤ η / 2 * Q + C₁ ^ 2 / (2 * η) * U := by
  have hscaled : (C₁ * D) ^ 2 ≤ (C₁ ^ 2 * U) * Q := by
    calc
      (C₁ * D) ^ 2 = C₁ ^ 2 * D ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (U * Q) :=
        mul_le_mul_of_nonneg_left hquad (sq_nonneg C₁)
      _ = (C₁ ^ 2 * U) * Q := by ring
  have hy := young_of_square_le
    (mul_nonneg hC₁ hD) (mul_nonneg (sq_nonneg C₁) hU) hQ
    (show 0 < η / 2 by positivity) hscaled
  have hid : (C₁ ^ 2 * U) / (4 * (η / 2)) = C₁ ^ 2 / (2 * η) * U := by
    field_simp [ne_of_gt hη]
    ring
  simpa only [hid] using hy

/-- Absorption and coercivity produce the scalar differential inequality. -/
theorem energy_differential_reduction {D U Q Ddot η lam C₁ C₂ : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hη : 0 < η) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁)
    (hquad : D ^ 2 ≤ U * Q) (hSob : lam * U ≤ D)
    (henergy : Ddot ≤ -η * Q + C₁ * D + C₂ * U) :
    Ddot + (η * lam / 2) * D ≤ (C₂ + C₁ ^ 2 / (2 * η)) * U := by
  have habs := absorb_lower_order hD hU hQ hη hC₁ hquad
  have hcoerc := spectral_coercivity hD hQ hlam hquad hSob
  have hscaled := mul_le_mul_of_nonneg_left hcoerc
    (show 0 ≤ η / 2 by positivity)
  nlinarith

/-- The coefficient remaining after absorption is nonnegative. -/
theorem absorbed_constant_nonneg {η C₁ C₂ : ℝ}
    (hη : 0 < η) (hC₂ : 0 ≤ C₂) : 0 ≤ C₂ + C₁ ^ 2 / (2 * η) := by
  positivity

/-- A decaying scalar source can be substituted after the energy reduction. -/
theorem energy_exponential_source {D U Q Ddot η lam C₁ C₂ C₀ r t : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hη : 0 < η) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hquad : D ^ 2 ≤ U * Q) (hSob : lam * U ≤ D)
    (henergy : Ddot ≤ -η * Q + C₁ * D + C₂ * U)
    (hsource : U ≤ C₀ * Real.exp (-r * t)) :
    Ddot + (η * lam / 2) * D ≤
      ((C₂ + C₁ ^ 2 / (2 * η)) * C₀) * Real.exp (-r * t) := by
  calc
    Ddot + (η * lam / 2) * D ≤ (C₂ + C₁ ^ 2 / (2 * η)) * U :=
      energy_differential_reduction hD hU hQ hη hlam hC₁ hquad hSob henergy
    _ ≤ (C₂ + C₁ ^ 2 / (2 * η)) * (C₀ * Real.exp (-r * t)) :=
      mul_le_mul_of_nonneg_left hsource (absorbed_constant_nonneg hη hC₂)
    _ = ((C₂ + C₁ ^ 2 / (2 * η)) * C₀) * Real.exp (-r * t) := by ring

end Cowling.Energy
