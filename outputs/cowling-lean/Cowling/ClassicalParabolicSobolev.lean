module

public import Cowling.ClassicalConductorPowerSobolev

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling
open Weak

/-- The five-dimensional Sobolev inequality on each time slice gives the
space exponent needed to increase the current power by a factor of seven fifths. -/
theorem conductor_parabolic_sobolev_slice {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (wall : SmoothBoundary G) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E 5 → ℝ}, (∀ x ∈ closure G, ContDiffAt ℝ 1 u x) → (∀ x, 0 < u x) →
      (∫ x in G, (u x)^(14/5:ℝ)) ≤
        K*(∫ x in G, (u x)^2)^(2/5:ℝ)*((∫ x in G, (u x)^2)+(∫ x in G, ‖gradient u x‖^2)) := by
  obtain ⟨K,hK,bound⟩ := conductor_local_sobolev_two ho hb wall
  refine ⟨K,hK,?_⟩
  intro u hu hup
  let f := fun x => (u x)^(4/5:ℝ)
  let g := fun x => (u x)^(2:ℝ)
  let E₀ := ∫ x in G, (u x)^2
  let J := ∫ x in G, ‖gradient u x‖^2
  have hc : ContinuousOn u (closure G) := fun x hx => (hu _ hx).continuousAt.continuousWithinAt
  have mem {h : E 5 → ℝ} (hh : ContinuousOn h (closure G)) (p : ℝ≥0∞) : MemLp h p (volume.restrict G) := by
    let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hh
    exact MemLp.of_bound ((hh.mono subset_closure).aestronglyMeasurable ho.measurableSet) M
      (ae_restrict_of_forall_mem ho.measurableSet (fun x hx => hM x (subset_closure hx)))
  have hpq : Real.HolderConjugate (5/2) (5/3) := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict G) hpq
    (f := f) (g := g) (ae_of_all _ fun x => Real.rpow_nonneg (hup x).le _)
    (ae_of_all _ fun x => Real.rpow_nonneg (hup x).le _)
    (mem ((Real.continuous_rpow_const (by norm_num : 0 ≤ (4/5:ℝ))).comp_continuousOn hc) _)
    (mem ((Real.continuous_rpow_const (by norm_num : 0 ≤ (2:ℝ))).comp_continuousOn hc) _)
  have left (x) : f x*g x = (u x)^(14/5:ℝ) := by
    dsimp only [f,g]; rw [←Real.rpow_add (hup x)]; norm_num
  have first (x) : (f x)^(5/2:ℝ) = (u x)^2 := by
    dsimp only [f]; rw [←Real.rpow_mul (hup x).le,←Real.rpow_two]; norm_num
  have second (x) : (g x)^(5/3:ℝ) = (u x)^(10/3:ℝ) := by
    dsimp only [g]; rw [←Real.rpow_mul (hup x).le]; norm_num
  simp only [left,first,second,show 1/(5/2:ℝ)=2/5 by norm_num,show 1/(5/3:ℝ)=3/5 by norm_num] at h
  have hE : 0 ≤ E₀ := integral_nonneg (fun _ => sq_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left (bound hu (fun x _ => hup x)) (Real.rpow_nonneg hE _)).trans_eq (by ring))

/-- Integration over the physical cylinder gives the usual time integral of
the spatial power. Its real power is the actual space-time Lebesgue norm. -/
theorem moser_cylinder_power {G : Set (E 5)} (hb : Bornology.IsBounded G) {t r p : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hp : 0 < p) {R : ℝ × E 5 → ℝ}
    (hc : ContinuousOn R (Icc (t-1) t ×ˢ closure G)) (hn : ∀ x, 0 ≤ R x) :
    lpNorm R (ENNReal.ofReal p) (volume.restrict (moserCylinder G t r)) =
      (∫ s in (t-r)..t, ∫ x in G, (R (s,x))^p)^(1/p) := by
  let f := fun x => (R x)^p
  have hm := moser_slab_memLp hb hr₁ hc (ENNReal.ofReal p)
  have hcap := (isCompact_Icc (a := t-1) (b := t)).prod hb.isCompact_closure
  have hi : IntegrableOn f (moserCylinder G t r) :=
    (((Real.continuous_rpow_const hp.le).comp_continuousOn hc).integrableOn_compact hcap).mono_set (moserCylinder_subset t hr₁)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,intervalIntegral.integral_of_le (sub_le_self t hr₀),integral_Ioc_eq_integral_Ioo]
  simp only [Real.norm_of_nonneg (hn _),one_div]
  congr 1
  change (∫ q in Ioo (t-r) t ×ˢ G, f q) = _
  rw [Measure.volume_eq_prod]
  apply setIntegral_prod f
  exact hi

/-- The integral over a bounded conductor varies continuously with the time
parameter whenever the integrand is jointly continuous on the closed slab. -/
theorem conductor_time_integral_continuous {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {a b : ℝ} {F : ℝ × E n → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ closure G)) :
    ContinuousOn (fun t => ∫ x in G, F (t,x)) (Icc a b) := by
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_bound_of_continuousOn hF
  apply continuousOn_of_dominated (μ := volume.restrict G) (bound := fun _ => M)
  · intro t ht
    have hs : ContinuousOn (fun x => F (t,x)) G := hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht,subset_closure hx⟩)
    exact hs.aestronglyMeasurable ho.measurableSet
  · intro t ht
    exact ae_restrict_of_forall_mem ho.measurableSet (fun x hx => hM (t,x) ⟨ht,subset_closure hx⟩)
  · exact integrable_const M
  · apply ae_restrict_of_forall_mem ho.measurableSet
    intro x hx
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,subset_closure hx⟩)

end Cowling
