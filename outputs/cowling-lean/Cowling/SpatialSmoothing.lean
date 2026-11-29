module

public import Cowling.WeakRotation
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section
noncomputable section
open Filter Set MeasureTheory Function ContinuousLinearMap
open scoped ContDiff Topology Convolution
namespace Cowling

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem spatial_l2_integral (f : Lp F 2 (volume : Measure (E n))) : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  simp_rw [←real_inner_self_eq_norm_sq]
  exact (L2.inner_def f f).symm

/-- Spatial smoothing averages a scalar or vector field with a translated scalar kernel. -/
def spatialSmooth (κ : E n → ℝ) (f : E n → F) : E n → F := convolution f κ (lsmul ℝ ℝ).flip volume

def translatedSpatialLp (b : Lp F 2 (volume : Measure (E n))) (y : E n) : Lp F 2 (volume : Measure (E n)) :=
  Lp.compMeasurePreserving (fun x => x-y) (measurePreserving_sub_right volume y) b

omit [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem translatedSpatialLp_continuous (b : Lp F 2 (volume : Measure (E n))) : Continuous (translatedSpatialLp b) := by
  let f : C(E n × E n,E n) := ⟨fun p => p.2-p.1,continuous_snd.sub continuous_fst⟩
  exact (continuous_const (y := b)).compMeasurePreservingLp f.curry.continuous
    (fun y => measurePreserving_sub_right volume y) (by norm_num)

omit [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem translatedSpatialLp_zero (b : Lp F 2 (volume : Measure (E n))) : translatedSpatialLp b 0 = b := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving b (measurePreserving_sub_right volume (0 : E n))] with x hx
  simpa [translatedSpatialLp] using hx

/-- A probability average of nearby translates has physical L² error bounded
by the same translation error. The estimate is valid for any representative of the field. -/
theorem spatial_average_translation_error (b : Lp F 2 (volume : Measure (E n))) (ν : Measure (E n)) [IsProbabilityMeasure ν]
    {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ᵐ y ∂ν, ‖translatedSpatialLp b y-b‖ ≤ ε) :
    let f := fun x : E n => ∫ y, b (x-y) ∂ν
    ∃ hf : MemLp f 2 volume, ‖hf.toLp f-b‖ ≤ ε := by
  let Z := fun (y x : E n) => b (x-y)-b x
  let k := fun p : E n × E n => ‖Z p.1 p.2‖^2
  have hm : Measurable (uncurry Z) := ((Lp.stronglyMeasurable b).measurable.comp
    (measurable_snd.sub measurable_fst)).sub ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)
  have hme : Measurable k := hm.norm.pow_const 2
  have hZ (y : E n) : translatedSpatialLp b y-b =ᵐ[volume] Z y := by
    filter_upwards [Lp.coeFn_sub (translatedSpatialLp b y) b,Lp.coeFn_compMeasurePreserving b (measurePreserving_sub_right volume y)] with x h₁ h₂
    change translatedSpatialLp b y x = _ at h₂
    rw [h₁,Pi.sub_apply,h₂]; rfl
  have hi (y) : Integrable (fun x => k (y,x)) volume := by
    have hz := (memLp_congr_ae (hZ y)).mp (Lp.memLp (translatedSpatialLp b y-b))
    exact (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have heq (y) : ∫ x, k (y,x) = ‖translatedSpatialLp b y-b‖^2 := by
    rw [←spatial_l2_integral]
    apply integral_congr_ae
    exact (hZ y).symm.mono (fun x hx => congrArg (fun v => ‖v‖^2) hx)
  have hiK : Integrable k (ν.prod volume) := by
    apply (integrable_prod_iff hme.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hi,?_⟩
    have he' (y) : ∫ x, ‖k (y,x)‖ = ‖translatedSpatialLp b y-b‖^2 := by
      simpa only [Real.norm_eq_abs,show ∀ y x, |k (y,x)| = k (y,x) from fun y x => abs_of_nonneg (sq_nonneg _)] using heq y
    simp_rw [he']
    apply (integrable_const (ε^2)).mono' (((translatedSpatialLp_continuous b).sub continuous_const).norm.pow 2).aestronglyMeasurable
    filter_upwards [hb] with y hy
    change ‖‖translatedSpatialLp b y-b‖^2‖ ≤ ε^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) he).mpr hy
  let G := fun x : E n => ∫ y, Z y x ∂ν
  have hGm : Measurable G := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hcv : ConvexOn ℝ univ (fun v : F => ‖v‖^2) := convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2
  have hJ : ∀ᵐ x ∂volume, ‖G x‖^2 ≤ ∫ y, k (y,x) ∂ν := by
    filter_upwards [hiK.prod_left_ae] with x hx
    have hz : MemLp (fun y => Z y x) 2 ν := (memLp_two_iff_integrable_sq_norm
      ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hx
    exact hcv.map_integral_le ((continuous_norm.pow 2).continuousOn) isClosed_univ
      (ae_of_all _ (fun _ => mem_univ _)) (hz.integrable (by norm_num)) hx
  have hG : MemLp G 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mpr
    apply hiK.integral_prod_right.mono' (hGm.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hJ] with x hx
    change ‖‖G x‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  let f := fun x : E n => ∫ y, b (x-y) ∂ν
  have hf : f =ᵐ[volume] fun x => G x+b x := by
    filter_upwards [hiK.prod_left_ae] with x hx
    have hz : MemLp (fun y => Z y x) 2 ν := (memLp_two_iff_integrable_sq_norm
      ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hx
    have h := integral_add (hz.integrable (by norm_num)) (integrable_const (μ := ν) (b x))
    simpa [Z,f,G] using h
  have hmem : MemLp f 2 volume := (memLp_congr_ae hf).mpr (hG.add (Lp.memLp b))
  refine ⟨hmem, (sq_le_sq₀ (norm_nonneg _) he).mp ?_⟩
  have hfun : hmem.toLp f-b =ᵐ[volume] G := by
    filter_upwards [Lp.coeFn_sub (hmem.toLp f) b,hmem.coeFn_toLp,hf] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃,add_sub_cancel_right]
  calc
    ‖hmem.toLp f-b‖^2 = ∫ x, ‖G x‖^2 := (spatial_l2_integral _).symm.trans
      (integral_congr_ae (hfun.mono (fun x hx => congrArg (fun v => ‖v‖^2) hx)))
    _ ≤ ∫ x, ∫ y, k (y,x) ∂ν := integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mp hG) hiK.integral_prod_right hJ
    _ = ∫ y, ‖translatedSpatialLp b y-b‖^2 ∂ν :=
      (integral_integral_swap (f := fun y x => k (y,x)) hiK).symm.trans (integral_congr_ae (ae_of_all _ heq))
    _ ≤ ∫ _ : E n, ε^2 ∂ν := by
      apply integral_mono_ae (hiK.integral_prod_left.congr (ae_of_all _ heq)) (integrable_const _)
      exact hb.mono (fun y hy => (sq_le_sq₀ (norm_nonneg _) he).mpr hy)
    _ = _ := by simp

/-- Translation continuity gives a radius which works for every nonnegative
smooth probability kernel supported in that ball. The estimate holds for both scalar and vector fields. -/
theorem spatial_smoothing_radius (b : Lp F 2 (volume : Measure (E n))) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (κ : E n → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ → (∀ x, 0 ≤ κ x) →
      (∫ x, κ x) = 1 → support κ ⊆ Metric.ball 0 δ →
      ∃ hf : MemLp (spatialSmooth κ (b : E n → F)) 2 volume, ‖hf.toLp _-b‖ ≤ ε := by
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp ((translatedSpatialLp_continuous b).continuousAt (x := 0)) ε he
  refine ⟨δ,hδ,?_⟩
  intro κ hk hK hpos hint hsup
  let ν := (volume : Measure (E n)).withDensity (fun y => ENNReal.ofReal (κ y))
  have hm : Measurable (fun y => ENNReal.ofReal (κ y)) := ENNReal.measurable_ofReal.comp hk.continuous.measurable
  have : IsProbabilityMeasure ν := by
    constructor
    change (volume.withDensity (fun y => ENNReal.ofReal (κ y))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (hk.continuous.integrable_of_hasCompactSupport hK) (ae_of_all _ hpos),
      hint,ENNReal.ofReal_one]
  have hb : ∀ᵐ y ∂ν, ‖translatedSpatialLp b y-b‖ ≤ ε := by
    apply (ae_withDensity_iff hm).mpr
    filter_upwards with y hy
    have hs := hsup (show y ∈ support κ from fun h => hy (by simp [h]))
    have h := (ht hs).le
    rwa [translatedSpatialLp_zero,dist_eq_norm] at h
  obtain ⟨hf,he'⟩ := spatial_average_translation_error b ν he.le hb
  let f := convolution (b : E n → F) κ (lsmul ℝ ℝ).flip volume
  have heq : (fun x : E n => ∫ y, b (x-y) ∂ν) = f := by
    funext x
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hpos _)]
    exact (convolution_eq_swap (L := (lsmul ℝ ℝ).flip) (f := (b : E n → F)) (g := κ)).symm
  have hf' : MemLp f 2 volume := heq ▸ hf
  refine ⟨hf',?_⟩
  change ‖hf'.toLp f-b‖ ≤ ε
  rw [←hf.toLp_congr hf' (ae_of_all _ (congrFun heq))]
  exact he'

end Cowling
