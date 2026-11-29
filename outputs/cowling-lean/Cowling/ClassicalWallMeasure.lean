module

public import Cowling.ClassicalWallLayers
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal NNReal BoundedContinuousFunction
namespace Cowling
open Weak

/-- On the layer carrying positive density this vector agrees with the
normalized defining gradient. Its bounded denominator gives a continuous
extension off the regular collar. -/
def wallLayerNormal {n : ℕ} (f : E n → ℝ) (m : ℝ) (x : E n) : E n :=
  (max m ‖gradient f x‖)⁻¹ • gradient f x

theorem wall_layer_normal_continuous {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) {m : ℝ} (hm : 0 < m) :
    Continuous (wallLayerNormal f m) :=
  (((continuous_const.max (cartesian_gradient_smooth hf).continuous.norm).inv₀
    (fun _ => (hm.trans_le (le_max_left ..)).ne')).smul (cartesian_gradient_smooth hf).continuous)

theorem RegularWallFunction.active_gradient {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) {m a : ℝ} (ha : 0 < a) (ham : 1 ≤ a*m)
    (hc : ∀ x ∈ closure G, |ρ.value x| ≤ m → m ≤ ‖gradient ρ.value x‖) {x : E n}
    (hx : wallLayerSlope ρ.value a x ≠ 0) : m ≤ ‖gradient ρ.value x‖ := by
  have h := wall_layer_support_strip _ ha hx
  exact hc x ((ρ.closed_inside ho x).mpr h.1) (h.2.trans ((inv_le_iff_one_le_mul₀ ha).mpr (by simpa only [mul_comm m a] using ham)))

/-- Weighting volume by the layer density gives a finite positive Borel
measure carried by the compact conductor closure. -/
def RegularWallFunction.layerMeasure {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (a : ℝ) (ha : 0 < a) : FiniteMeasure (E n) :=
  let w := wallLayerDensity ρ.value a
  have hi : Integrable w volume := (wall_layer_density_continuous ρ.smooth a).integrable_of_hasCompactSupport
    (hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (ρ.layer_density_support ho ha))
  ⟨volume.withDensity (fun x => ENNReal.ofReal (w x)),isFiniteMeasure_withDensity
    ((lintegral_ofReal_le_lintegral_enorm w).trans_lt hi.hasFiniteIntegral).ne⟩

theorem RegularWallFunction.layer_integral {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {a : ℝ} (ha : 0 < a) (b : E n → ℝ) :
    (∫ x, b x ∂(ρ.layerMeasure ho hb a ha : Measure (E n))) = ∫ x, wallLayerDensity ρ.value a x*b x := by
  change (∫ x, b x ∂volume.withDensity (fun x => ENNReal.ofReal (wallLayerDensity ρ.value a x))) = _
  have hmeas : Measurable (fun x => ENNReal.ofReal (wallLayerDensity ρ.value a x)) :=
    ENNReal.measurable_ofReal.comp (wall_layer_density_continuous ρ.smooth a).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  have hn : 0 ≤ wallLayerDensity ρ.value a x := mul_nonneg (wall_layer_slope_nonneg _ ha.le x) (norm_nonneg _)
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul]

theorem RegularWallFunction.layer_carried {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(ρ.layerMeasure ho hb a ha : Measure (E n)), x ∈ closure G := by
  change ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (wallLayerDensity ρ.value a x)), x ∈ closure G
  have hmeas : Measurable (fun x => ENNReal.ofReal (wallLayerDensity ρ.value a x)) :=
    ENNReal.measurable_ofReal.comp (wall_layer_density_continuous ρ.smooth a).measurable
  rw [ae_withDensity_iff hmeas]
  filter_upwards with x hx
  exact ρ.layer_density_support ho ha (subset_tsupport _ (fun hz => hx (by simp [hz])))

theorem RegularWallFunction.layer_bound {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {m : ℝ} (hm : 0 < m)
    (hc : ∀ x ∈ closure G, |ρ.value x| ≤ m → m ≤ ‖gradient ρ.value x‖) :
    ∃ C : ℝ≥0, ∀ a (ha : 0 < a), 1 ≤ a*m → (ρ.layerMeasure ho hb a ha).mass ≤ C := by
  let V := gradient ρ.value
  have hV : ContDiff ℝ 1 V := (cartesian_gradient_smooth ρ.smooth).of_le (by simp)
  let I := ∫ x in G, |divergence V x|
  have hI : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨⟨I/m,div_nonneg hI hm.le⟩,?_⟩
  intro a ha ham
  let w := wallLayerDensity ρ.value a
  let μ := ρ.layerMeasure ho hb a ha
  have hw : Continuous w := wall_layer_density_continuous ρ.smooth a
  have hkw : HasCompactSupport w := hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (ρ.layer_density_support ho ha)
  have hi := hw.integrable_of_hasCompactSupport (μ := volume) hkw
  have hmass : (μ.mass : ℝ) = ∫ x, w x := by
    simpa only [μ,FiniteMeasure.mass,integral_const,smul_eq_mul,mul_one,FiniteMeasure.measureReal_eq_coe_coeFn] using ρ.layer_integral ho hb ha (fun _ => (1:ℝ))
  have hmul : m*(∫ x, w x) ≤ ∫ x, w x*‖V x‖ := by
    rw [←integral_const_mul]
    apply integral_mono (hi.const_mul m) ((hw.mul hV.continuous.norm).integrable_of_hasCompactSupport hkw.mul_right)
    intro x
    by_cases hz : wallLayerSlope ρ.value a x = 0
    · simp [w,wallLayerDensity,hz]
    · change m*w x ≤ w x*‖V x‖
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left (ρ.active_gradient ho ha ham hc hz)
        (mul_nonneg (wall_layer_slope_nonneg _ ha.le x) (norm_nonneg _))
  have he : (∫ x, w x*‖V x‖) = ∫ x, wallLayerCut ρ.value a x*divergence V x := by
    rw [←ρ.layer_flux hb ha hV]
    apply integral_congr_ae
    filter_upwards with x
    change wallLayerSlope ρ.value a x*‖V x‖*‖V x‖ = wallLayerSlope ρ.value a x*inner ℝ (V x) (V x)
    rw [real_inner_self_eq_norm_sq,sq,mul_assoc]
  have hupper : (∫ x, wallLayerCut ρ.value a x*divergence V x) ≤ I := by
    have hdiv := cartesian_divergence_continuous hV
    have hint := (hdiv.abs.continuousOn.integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set (subset_closure (s := G))
    dsimp only [I]
    rw [←integral_indicator ho.measurableSet]
    apply integral_mono (((wall_layer_cut_regular ρ.smooth a).continuous.mul hdiv).integrable_of_hasCompactSupport (ρ.layer_cut_support hb ha.le).mul_right)
      ((integrable_indicator_iff ho.measurableSet).mpr hint)
    intro x
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.smoothTransition.nonneg _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _))
    · have hn := le_of_not_gt (fun h => hx ((ρ.inside x).mpr h))
      have hz : wallLayerCut ρ.value a x = 0 := Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hn)
      simp [hx,hz]
  apply NNReal.coe_le_coe.mp
  change (μ.mass : ℝ) ≤ I/m
  rw [hmass,le_div_iff₀ hm,mul_comm]
  exact (hmul.trans_eq he).trans hupper

/-- Integrating against the inner-layer measure and its unit normal recovers
the cutoff divergence exactly whenever the layer lies in the regular collar. -/
theorem RegularWallFunction.normal_layer_integral {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ham : 1 ≤ a*m)
    (hc : ∀ x ∈ closure G, |ρ.value x| ≤ m → m ≤ ‖gradient ρ.value x‖)
    {V : E n → E n} (hV : ContDiff ℝ 1 V) :
    (∫ x, inner ℝ (wallLayerNormal ρ.value m x) (V x) ∂(ρ.layerMeasure ho hb a ha : Measure (E n))) =
      ∫ x, wallLayerCut ρ.value a x*divergence V x := by
  rw [ρ.layer_integral,←ρ.layer_flux hb ha hV]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hz : wallLayerSlope ρ.value a x = 0
  · simp [wallLayerDensity,hz]
  · have hn := ρ.active_gradient ho ha ham hc hz
    simp only [wallLayerDensity,wallLayerNormal,max_eq_right hn,real_inner_smul_left]
    field_simp [(hm.trans_le hn).ne']

end Cowling
