module

public import Cowling.ClassicalSobolevWallLayer
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling
open Weak

/-- The powers of the cutoffs converge in the integral to the corresponding
power on the conductor. This includes points on the walls of all cavities. -/
theorem RegularWallFunction.cut_power_limit {G : Set (E 5)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {a : ℕ → ℝ} (hpos : ∀ k, 0 < a k)
    (ha : Tendsto a atTop atTop) {f : E 5 → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => ∫ x, (wallLayerCut ρ.value (a k) x * f x)^p)
      atTop (𝓝 (∫ x in G, (f x)^p)) := by
  let v := fun x => (f x)^p
  have hv : Continuous v := (Real.continuous_rpow_const hp.le).comp hf
  have hi : Integrable (G.indicator v) volume := (integrable_indicator_iff ho.measurableSet).mpr
    ((hv.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
  have outside (x) (hx : x ∉ G) (k) : wallLayerCut ρ.value (a k) x = 0 :=
    Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos k).le)
      (le_of_not_gt (fun h => hx ((ρ.inside x).mpr h))))
  change Tendsto _ atTop (𝓝 (∫ x in G, v x))
  rw [← integral_indicator ho.measurableSet]
  apply tendsto_integral_of_dominated_convergence (G.indicator v) (fun k =>
    ((Real.continuous_rpow_const hp.le).comp ((wall_layer_cut_regular ρ.smooth (a k)).continuous.mul hf)).aestronglyMeasurable) hi
  · intro k
    filter_upwards with x
    change ‖(wallLayerCut ρ.value (a k) x * f x)^p‖ ≤ G.indicator v x
    by_cases hx : x ∈ G
    · have hcut : 0 ≤ wallLayerCut ρ.value (a k) x := Real.smoothTransition.nonneg _
      rw [indicator_of_mem hx,Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hcut (h₀ x)) p)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.smoothTransition.nonneg _) (h₀ x))
        (mul_le_of_le_one_left (h₀ x) (Real.smoothTransition.le_one _)) hp.le
    · simp only [outside x hx k,zero_mul,Real.zero_rpow hp.ne',norm_zero,indicator_of_notMem hx,le_rfl]
  · filter_upwards with x
    by_cases hx : x ∈ G
    · apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually_ge_atTop ((-ρ.value x)⁻¹)] with k hk
      have hs := neg_pos.mpr ((ρ.inside x).mp hx)
      have h := mul_le_mul_of_nonneg_right hk hs.le
      rw [inv_mul_cancel₀ hs.ne'] at h
      have he : wallLayerCut ρ.value (a k) x = 1 := Real.smoothTransition.one_of_one_le (by simpa only [mul_neg,neg_mul] using h)
      change G.indicator v x = (wallLayerCut ρ.value (a k) x * f x)^p
      simp [hx,he,v]
    · apply tendsto_const_nhds.congr
      intro k
      change G.indicator v x = (wallLayerCut ρ.value (a k) x * f x)^p
      simp [hx,outside x hx k,hp.ne']

/-- In five dimensions, the whole-space first-order Sobolev inequality bounds
the five-fourths power of a compactly supported nonnegative scalar. -/
theorem euclidean_sobolev_one_five :
    ∃ S : ℝ, 0 < S ∧ ∀ {f : E 5 → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → (∫ x, (f x)^(5/4:ℝ))^(4/5:ℝ) ≤ S*(∫ x, ‖gradient f x‖) := by
  let q : ℝ≥0 := 5/4
  let S := eLpNormLESNormFDerivOneConst (volume : Measure (E 5)) q
  refine ⟨(S:ℝ)+1,by positivity,?_⟩
  intro f hf hk hpos
  have hq : NNReal.HolderConjugate (Module.finrank ℝ (E 5)) q := by
    rw [← NNReal.holderConjugate_coe_iff, Real.holderConjugate_iff]
    norm_num [finrank_euclideanSpace_fin,q]
  have hs := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure (E 5)) hf hk hq
  have hc := hf.continuous_fderiv (by decide)
  have hm := hc.memLp_of_hasCompactSupport (μ := volume) (p := 1) (hk.fderiv ℝ)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.eLpNorm_ne_top) hs
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm,toReal_eLpNorm,
    lpNorm_nnreal_eq_integral_norm_rpow (by norm_num [q]) hf.continuous.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hc.aestronglyMeasurable] at h
  have eq (x) : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by rw [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map]
  simp only [Real.norm_of_nonneg (hpos _),eq] at h
  norm_num [q] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by dsimp [S,q]; linarith) (integral_nonneg (fun _ => norm_nonneg _))

/-- A bounded smooth conductor in five dimensions obeys the inhomogeneous
first-order Sobolev inequality even when its scalar has nonzero wall values. -/
theorem conductor_sobolev_one {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (wall : SmoothBoundary G) :
    ∃ S : ℝ, 0 < S ∧ ∀ {f : E 5 → ℝ}, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) →
      (∫ x in G, (f x)^(5/4:ℝ))^(4/5:ℝ) ≤ S*(∫ x in G, f x+‖gradient f x‖) := by
  obtain ⟨ρ⟩ := smooth_wall_global_defining_function ho wall hb
  obtain ⟨m,C,hm,hC,bound⟩ := ρ.sobolev_cut_gradient ho hb
  obtain ⟨S,hS,hs⟩ := euclidean_sobolev_one_five
  refine ⟨S*C,mul_pos hS hC,?_⟩
  intro f hf hpos
  let a (n : ℕ) := (n:ℝ)+m⁻¹
  have ha (n) : 0 < a n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (inv_pos.mpr hm)
  have ham (n) : 1 ≤ a n*m := by
    dsimp only [a]
    rw [add_mul,inv_mul_cancel₀ hm.ne']
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hm.le)
  have hat : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := m⁻¹))
  have hl := ρ.cut_power_limit ho hb ha hat hf.continuous hpos (by norm_num : 0 < (5/4:ℝ))
  have hl' := ((Real.continuous_rpow_const (by norm_num : 0 ≤ (4/5:ℝ))).tendsto _).comp hl
  apply le_of_tendsto hl'
  filter_upwards with n
  have h := hs (((wall_layer_cut_regular ρ.smooth (a n)).of_le (by simp) : ContDiff ℝ 1 _).mul hf)
    (ρ.layer_cut_support hb (ha n).le).mul_right (fun x => mul_nonneg (Real.smoothTransition.nonneg _) (hpos x))
  exact h.trans ((mul_le_mul_of_nonneg_left (bound (ha n) (ham n) hf hpos) hS.le).trans_eq (mul_assoc ..).symm)

end Cowling
