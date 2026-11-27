module

public import Cowling.Decay
public import Cowling.Energy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
This module proves the scalar integrating-factor argument used after the
poloidal energy reduction. Differentiability and the differential inequality
are explicit hypotheses. Exponential decay is a conclusion, not a hypothesis.
-/

noncomputable section

namespace Cowling

/-- An exponential supersolution dominates an exponentially forced scalar
differential inequality when its initial value and forcing coefficient do. -/
theorem exponential_forced_bound
    {D d : ℝ → ℝ} {κ r A γ K : ℝ}
    (hA : 0 ≤ A) (hγr : γ ≤ r)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt D (d t) t)
    (hineq : ∀ t : ℝ, 0 ≤ t →
      d t + κ * D t ≤ A * Real.exp (-r * t))
    (hinit : D 0 ≤ K) (hamp : A ≤ (κ - γ) * K) :
    ∀ t : ℝ, 0 ≤ t → D t ≤ K * Real.exp (-γ * t) := by
  let H : ℝ → ℝ := fun t =>
    Real.exp (κ * t) * (D t - K * Real.exp (-γ * t))
  let Hdot : ℝ → ℝ := fun t =>
    Real.exp (κ * t) *
      (d t + κ * D t - (κ - γ) * K * Real.exp (-γ * t))
  have hHderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt H (Hdot t) t := by
    intro t ht
    have hek : HasDerivAt (fun s : ℝ => Real.exp (κ * s))
        (Real.exp (κ * t) * κ) t := by
      simpa using ((hasDerivAt_id' t).const_mul κ).exp
    have heg : HasDerivAt (fun s : ℝ => K * Real.exp (-γ * s))
        (K * (Real.exp (-γ * t) * (-γ))) t := by
      simpa using (((hasDerivAt_id' t).const_mul (-γ)).exp).const_mul K
    dsimp [H, Hdot]
    convert hek.mul ((hderiv t ht).sub heg) using 1
    simp only [Pi.sub_apply]
    ring
  have hHnonpos : ∀ t : ℝ, 0 ≤ t → Hdot t ≤ 0 := by
    intro t ht
    have he := exp_neg_mul_le_of_rate_le hγr ht
    have hforcing : A * Real.exp (-r * t) ≤
        ((κ - γ) * K) * Real.exp (-γ * t) := by
      calc
        A * Real.exp (-r * t) ≤ A * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_left he hA
        _ ≤ ((κ - γ) * K) * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right hamp (Real.exp_pos _).le
    have hbracket :
        d t + κ * D t - (κ - γ) * K * Real.exp (-γ * t) ≤ 0 := by
      linarith [hineq t ht]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbracket
  have hanti : AntitoneOn H (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := Hdot) (convex_Ici (0 : ℝ))
    · intro t ht
      exact (hHderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hHderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hHnonpos t (interior_subset ht)
  have hH0 : H 0 ≤ 0 := by simpa [H] using sub_nonpos.mpr hinit
  intro t ht
  have hHt : H t ≤ 0 :=
    (hanti (a := 0) (b := t) (by simp) ht ht).trans hH0
  have hproduct : Real.exp (κ * t) * (D t - K * Real.exp (-γ * t)) ≤
      Real.exp (κ * t) * 0 := by
    simpa [H] using hHt
  exact sub_nonpos.mp ((mul_le_mul_iff_right₀ (Real.exp_pos (κ * t))).mp hproduct)

/-- Positive damping and an exponentially decaying source yield an exponential
upper bound. The proof chooses half the slower rate, so resonance is included. -/
theorem expUpperBoundFrom_of_exponential_forced
    {D d : ℝ → ℝ} {κ r A : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hA : 0 ≤ A)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt D (d t) t)
    (hineq : ∀ t : ℝ, 0 ≤ t →
      d t + κ * D t ≤ A * Real.exp (-r * t)) :
    ExpUpperBoundFrom D 0 := by
  let γ : ℝ := min κ r / 2
  have hmin : 0 < min κ r := lt_min hκ hr
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγκ : γ < κ := by
    dsimp [γ]
    linarith [min_le_left κ r]
  have hγr : γ ≤ r := by
    dsimp [γ]
    linarith [min_le_right κ r]
  have hgap : 0 < κ - γ := sub_pos.mpr hγκ
  let K : ℝ := max (D 0) (A / (κ - γ))
  have hK : 0 ≤ K :=
    (div_nonneg hA hgap.le).trans (le_max_right _ _)
  have hinit : D 0 ≤ K := le_max_left _ _
  have hamp : A ≤ (κ - γ) * K := by
    have hm : A / (κ - γ) ≤ K := le_max_right _ _
    have hh : A ≤ K * (κ - γ) := (div_le_iff₀ hgap).mp hm
    nlinarith
  exact ⟨K, γ, hK, hγ,
    exponential_forced_bound hA hγr hderiv hineq hinit hamp⟩

/-- This theorem combines the verified energy algebra with the verified
integrating-factor argument. The PDE, Sobolev, and source estimates remain
explicit pointwise hypotheses, and they imply decay of the energy profile. -/
theorem energy_expUpperBoundFrom
    {D U Q d : ℝ → ℝ} {η lam C₁ C₂ C₀ r : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt D (d t) t)
    (hD : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t)
    (hU : ∀ t : ℝ, 0 ≤ t → 0 ≤ U t)
    (hQ : ∀ t : ℝ, 0 ≤ t → 0 ≤ Q t)
    (hquad : ∀ t : ℝ, 0 ≤ t → (D t) ^ 2 ≤ U t * Q t)
    (hSob : ∀ t : ℝ, 0 ≤ t → lam * U t ≤ D t)
    (henergy : ∀ t : ℝ, 0 ≤ t →
      d t ≤ -η * Q t + C₁ * D t + C₂ * U t)
    (hsource : ∀ t : ℝ, 0 ≤ t → U t ≤ C₀ * Real.exp (-r * t)) :
    ExpUpperBoundFrom D 0 := by
  apply expUpperBoundFrom_of_exponential_forced
    (κ := η * lam / 2) (r := r)
    (A := (C₂ + C₁ ^ 2 / (2 * η)) * C₀)
  · positivity
  · exact hr
  · exact mul_nonneg (Energy.absorbed_constant_nonneg hη hC₂) hC₀
  · exact hderiv
  · intro t ht
    exact Energy.energy_exponential_source
      (hD t ht) (hU t ht) (hQ t ht) hη hlam hC₁ hC₂
      (hquad t ht) (hSob t ht) (henergy t ht) (hsource t ht)

end Cowling
