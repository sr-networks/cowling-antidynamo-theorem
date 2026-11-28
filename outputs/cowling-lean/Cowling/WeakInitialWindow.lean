module

public import Cowling.WeakUniqueness

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Every rough initial field has uniform finite-time energy control. The
first unit interval contains a graph time at which the current is bounded
by the initial energy and any prescribed almost-everywhere property holds. -/
theorem solution_initial_window {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ Q K : ℝ, 0 ≤ Q ∧ 0 < K ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J →
        (∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ Real.exp (2*Q*t)*‖B 0‖^2) ∧
        (∫ r in Ioc 0 1, ‖J r‖^2) ≤ K*‖B 0‖^2 ∧
        ∀ P : ℝ → Prop, (∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 1), P r) →
          ∃ s ∈ Ioo (0:ℝ) 1, P s ∧ CurlGraph G (B s) (J s) ∧ ‖J s‖^2 ≤ K*‖B 0‖^2 := by
  obtain ⟨Q,hQ,h⟩ := uniform_faraday_garding geo ha hL (η₁ := M)
  let D := Q*Real.exp (2*Q)
  let K := (2*D+1)/a
  have hD : 0 ≤ D := mul_nonneg hQ (Real.exp_pos _).le
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Q,K,hQ,hK,?_⟩
  intro c hc B J sol
  let p := fun r => emfPair G c B J (J r) r
  let E := fun r => ‖B r‖^2/2
  have hl := h c hc B J sol
  have htime {t : ℝ} (ht : 0 ≤ t) := solution_magnetic_energy_identity geo ha hM hL hc sol le_rfl ht
  have hb t (ht : 0 ≤ t) : ‖B t‖^2 ≤ Real.exp (2*Q*t)*‖B 0‖^2 := by
    obtain ⟨hac,hd⟩ := faraday_observation_ac (v := E) (f := p) ht (htime ht).1 (fun r hr => (htime hr.1).2)
    have hμ := Measure.restrict_mono (show Ioc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1.le) (le_refl volume)
    have hsign : ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv E r+ (-(2*Q))*E r ≤ 0 := by
      rw [←restrict_Ioc_eq_restrict_Icc]
      filter_upwards [hd,ae_mono hμ hl] with r he hr
      rw [he.deriv]; dsimp [E,p]; nlinarith only [hr,mul_nonneg ha.le (sq_nonneg ‖J r‖)]
    have hbound := ac_forced_energy_bound (s := 0) (t := t) (D := E) (κ := -(2*Q)) (r := -(2*Q))
      (γ := -(2*Q)) (A := 0) ht hac le_rfl le_rfl (le_refl (E 0)) (by simp) (by simpa using hsign)
    simp only [E,sub_zero,neg_neg] at hbound
    linarith only [hbound]
  have hj := sol.currentL2 1 (by norm_num)
  have hji : IntegrableOn (fun r => ‖J r‖^2) (Ioc 0 1) :=
    ((memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  have hp : (∫ r in Ioc 0 1, p r) ≤ D*‖B 0‖^2 - a/2*(∫ r in Ioc 0 1, ‖J r‖^2) := by
    let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
    have hn : Integrable (fun _ : ℝ => D*‖B 0‖^2) μ := integrable_const _
    have hμ := Measure.restrict_mono (show Ioc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1.le) (le_refl volume)
    calc
      _ ≤ ∫ r in Ioc 0 1, D*‖B 0‖^2-a/2*‖J r‖^2 := by
        apply integral_mono_ae (htime (by norm_num : (0:ℝ) ≤ 1)).1 (hn.sub (hji.const_mul _))
        filter_upwards [ae_mono hμ hl,ae_restrict_mem measurableSet_Ioc] with r hr ht
        have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity : 0 ≤ 2*Q) ht.2)
        have hx := (hb r ht.1.le).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
        exact hr.trans (sub_le_sub_right ((mul_le_mul_of_nonneg_left hx hQ).trans_eq (mul_assoc ..).symm) _)
      _ = _ := by
        rw [integral_sub hn (hji.const_mul _)]
        change (∫ _r in Ioc (0:ℝ) 1, D*‖B 0‖^2)-(∫ r in Ioc 0 1, a/2*‖J r‖^2) = _
        simp [integral_const_mul,measureReal_def,Real.volume_Ioc]
  have hbudget : (∫ r in Ioc 0 1, ‖J r‖^2) ≤ K*‖B 0‖^2 := by
    have ht := (htime (by norm_num : (0:ℝ) ≤ 1)).2
    change _ = ∫ r in Ioc 0 1, p r at ht
    rw [←ht] at hp; dsimp [K]; field_simp; nlinarith only [hp,sq_nonneg ‖B 1‖]
  refine ⟨hb,hbudget,?_⟩
  intro P hP
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hμ := Measure.restrict_mono (show Ioo (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1.le) (le_refl volume)
  have hμ₀ : NeZero μ := ⟨by simp [μ,Measure.restrict_eq_zero,Real.volume_Ioo]⟩
  by_contra! hnone
  have hgt : ∀ᵐ r ∂μ, K*‖B 0‖^2 < ‖J r‖^2 := by
    filter_upwards [hP,ae_mono hμ sol.graph,ae_restrict_mem measurableSet_Ioo] with r hpr hg hr
    exact hnone r hr hpr hg
  have hj' := hji.mono_set Ioo_subset_Ioc_self
  have hle := hgt.mono (fun _ h => h.le)
  have he₁ : (∫ _r, K*‖B 0‖^2 ∂μ) = K*‖B 0‖^2 := by simp [μ,measureReal_def,Real.volume_Ioo]
  have he₂ : (∫ r, ‖J r‖^2 ∂μ) ≤ ∫ _r, K*‖B 0‖^2 ∂μ := by
    rw [he₁]; exact integral_Ioc_eq_integral_Ioo.symm.trans_le hbudget
  have heq := (integral_eq_iff_of_ae_le (integrable_const (K*‖B 0‖^2)) hj' hle).mp
    (le_antisymm (integral_mono_ae (integrable_const _) hj' hle) he₂)
  obtain ⟨_,hs,he⟩ := (hgt.and heq).exists
  exact hs.ne he

end Cowling.Weak
