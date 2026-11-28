module
public import Cowling.WeakConductorPaths
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory Function ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal
namespace Cowling.Weak

theorem cartesian_linear_apply (A : E 3 →L[ℝ] ℝ) (v : E 3) :
    A v = ∑ i : Fin 3, v i * A (cartesianBasis i) := by
  have hv : v = ∑ i : Fin 3, v i • cartesianBasis i := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three,cartesianBasis,EuclideanSpace.single]
  conv_lhs => rw [hv]
  simp [map_sum]

/-- The derivative of a spatial mollification samples only the weak conductor
gradient whenever the reflected kernel fits inside the conductor. -/
theorem interior_mollified_partial {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L)
    (β : ContDiffBump (0 : E 3)) {x : E 3} (hx : closedBall x β.rOut ⊆ G) :
    let u := convolution (G.indicator Ω) (β.normed volume) (lsmul ℝ ℝ).flip volume
    ∀ i : Fin 3, |spatialPartial i u x| ≤ L := by
  classical
  let k := β.normed (volume : Measure (E 3))
  have hk : ContDiff ℝ ∞ k := β.contDiff_normed
  have hK : HasCompactSupport k := β.hasCompactSupport_normed
  have hG := geo.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact geo.bounded.measure_lt_top⟩
  have hi : IntegrableOn Ω G := (integrable_const L).mono' sl.value_measurable sl.value_bound
  have hl := (hi.integrable_indicator hG).locallyIntegrable
  let φ := reflectedKernelTest hk hK x
  have hs : tsupport (φ : E 3 → ℝ) ⊆ G := by
    apply Subset.trans _ hx
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have h : x-y ∈ support k := hy
    rw [show support k = ball 0 β.rOut from β.support_normed_eq] at h
    rw [mem_ball,dist_zero_right] at h
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev]; exact h.le
  dsimp only
  intro i
  let D := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  have hfd := hK.hasFDerivAt_convolution_right D hl (hk.of_le (by norm_num)) x
  have hpart : spatialPartial i (convolution (G.indicator Ω) k D volume) x =
      ∫ y in G, Ω y*spatialPartial i k (x-y) := by
    rw [spatialPartial,hfd.fderiv,convolution_precompR_apply D hl (hK.fderiv ℝ) (hk.continuous_fderiv (by simp))]
    change (∫ y, spatialPartial i k (x-y)*G.indicator Ω y) = _
    rw [← integral_indicator hG]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ G <;> simp [hy,mul_comm]
  have hv := sl.parts φ hs i
  have he : (∫ y in G, Ω y*spatialPartial i k (x-y)) = ∫ y in G, g y i*φ y := by
    simp only [φ,reflectedKernelTest_partial,mul_neg,integral_neg,neg_inj] at hv
    exact hv
  have hiφ : Integrable (φ : E 3 → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφ y : 0 ≤ φ y := β.nonneg_normed (x-y)
  have hmass : (∫ y in G, φ y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => notMem_support.mp (fun h => hy (hs (subset_tsupport _ h))))]
    change (∫ y, k (x-y)) = 1
    rw [integral_sub_left_eq_self]; exact β.integral_normed
  have hgm := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable sl.grad_measurable
  have hgb : ∀ᵐ y ∂volume.restrict G, |g y i| ≤ L := sl.grad_bound.mono (fun y hy => (PiLp.norm_apply_le _ _).trans hy)
  have hi' : IntegrableOn (fun y => g y i*φ y) G := hiφ.integrableOn.bdd_mul hgm hgb
  change |spatialPartial i (convolution (G.indicator Ω) k D volume) x| ≤ L
  rw [hpart,he]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi'.abs (hiφ.integrableOn.const_mul L) ?_).trans_eq ?_)
  · filter_upwards [hgb] with y hy
    rw [abs_mul,abs_of_nonneg (hφ y)]
    exact mul_le_mul_of_nonneg_right hy (hφ y)
  · rw [integral_const_mul,hmass,mul_one]

/-- Lebesgue differentiation and the interior derivative bound give one smooth
approximating sequence with an eventual Lipschitz bound on each interior segment. -/
theorem rotation_slice_approximation {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (hL : 0 ≤ L) (sl : RotationSlice G Ω g L) :
    ∃ u : ℕ → E 3 → ℝ, (∀ᵐ x ∂volume.restrict G, Tendsto (fun n => u n x) atTop (𝓝 (Ω x))) ∧
      ∀ y p, segment ℝ y p ⊆ G → ∀ᶠ n in atTop, dist (u n y) (u n p) ≤ 3*L*dist y p := by
  classical
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hr n : 0 < r n := by dsimp [r]; positivity
  let β (n : ℕ) : ContDiffBump (0 : E 3) := ⟨r n/2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  let u n := convolution (G.indicator Ω) ((β n).normed volume) (lsmul ℝ ℝ).flip volume
  have hG := geo.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact geo.bounded.measure_lt_top⟩
  have hi : IntegrableOn Ω G := (integrable_const L).mono' sl.value_measurable sl.value_bound
  have hl := (hi.integrable_indicator hG).locallyIntegrable
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := β)
    (K := 2) hlim (Eventually.of_forall (fun n => by change r n ≤ 2*(r n/2); linarith)) hl
  refine ⟨u,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae (s := G) hc,ae_restrict_mem hG] with x hx hmem
    simpa only [u,convolution_flip,indicator_of_mem hmem] using hx
  · intro y p hs
    have hcompact : IsCompact (segment ℝ y p) := by
      rw [segment_eq_image' ℝ]; exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ,hδ,ht⟩ := hcompact.exists_thickening_subset_open geo.isOpen hs
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
    have hsmooth : ContDiff ℝ ∞ (u n) := (β n).hasCompactSupport_normed.contDiff_convolution_right _ hl (β n).contDiff_normed
    have hnorm (x) (hx : x ∈ segment ℝ y p) : ‖fderiv ℝ (u n) x‖ ≤ 3*L := by
      have hball : closedBall x (β n).rOut ⊆ G := fun z hz =>
        ht (mem_thickening_iff.mpr ⟨x,hx,lt_of_le_of_lt hz hn⟩)
      have hgrad := interior_mollified_partial geo sl (β n) hball
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [cartesian_linear_apply,Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin 3, ‖v‖*L := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le v i) (hgrad i) (abs_nonneg _) (norm_nonneg v))
        _ = _ := by simp; ring
    have h := (convex_segment y p).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hsmooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) hnorm
      (right_mem_segment ℝ y p) (left_mem_segment ℝ y p)
    simpa only [dist_eq_norm] using h

/-- Every bounded interior function with bounded distributional gradient has
a bounded global Lipschitz representative on this conductor. The Lipschitz
constant depends only on the geometry and the common interior bound. -/
theorem geometry_bounded_lipschitz_extension {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ≥0, ∀ {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ}, 0 ≤ L → RotationSlice G Ω g L →
      ∃ F : E 3 → ℝ, LipschitzWith (C*Real.toNNReal L) F ∧
        (∀ x, |F x| ≤ L) ∧ F =ᵐ[volume.restrict G] Ω := by
  classical
  obtain ⟨δ,C,hδ,hC,hpaths⟩ := geometry_short_segments geo
  let K := max (3*C) (2/δ)
  have hK : 0 ≤ K := le_max_of_le_left (by positivity)
  refine ⟨Real.toNNReal K,?_⟩
  intro Ω g L hL sl
  obtain ⟨u,hconv,hd⟩ := rotation_slice_approximation geo hL sl
  let A := {x | x ∈ G ∧ |Ω x| ≤ L ∧ Tendsto (fun n => u n x) atTop (𝓝 (Ω x))}
  have hA : ∀ᵐ x ∂volume.restrict G, x ∈ A := by
    filter_upwards [ae_restrict_mem geo.isOpen.measurableSet,sl.value_bound,hconv] with x hx hb hc
    exact ⟨hx,hb,hc⟩
  have hLip : LipschitzOnWith (Real.toNNReal K * Real.toNNReal L) Ω A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [NNReal.coe_mul,Real.coe_toNNReal _ hL,Real.coe_toNNReal _ hK]
    by_cases hxy : dist x y < δ
    · obtain ⟨p,hx',hy',hlen⟩ := hpaths x hx.1 y hy.1 hxy
      apply le_of_tendsto (hx.2.2.dist hy.2.2)
      filter_upwards [hd x p hx',hd y p hy'] with n hn hm
      have h := dist_triangle_right (u n x) (u n y) (u n p)
      have hK' : 3*C ≤ K := le_max_left _ _
      nlinarith only [h,hn,hm,mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 3*L),
        mul_le_mul_of_nonneg_right hK' (mul_nonneg hL (dist_nonneg (x := x) (y := y)))]
    · have hfar : 2 ≤ K*dist x y := by
        calc
          _ = (2/δ)*δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ K*dist x y := mul_le_mul (le_max_right _ _) (le_of_not_gt hxy) hδ.le hK
      have h := dist_triangle_right (Ω x) (Ω y) 0
      simp only [Real.dist_eq,sub_zero] at h
      rw [Real.dist_eq]
      nlinarith only [h,hx.2.1,hy.2.1,mul_le_mul_of_nonneg_right hfar hL]
  obtain ⟨f,hf,he⟩ := hLip.extend_real
  let F := fun x => max (-L) (min L (f x))
  refine ⟨F,(hf.const_min L).const_max (-L),fun x => abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩,?_⟩
  filter_upwards [hA] with x hx
  have hb := abs_le.mp hx.2.1
  simp [F,← he hx,min_eq_right hb.2,max_eq_right hb.1]

end Cowling.Weak
