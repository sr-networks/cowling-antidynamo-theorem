module

public import Cowling.WeakRotation
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

/-! Spatial convolution approximates finite-energy solenoidal, rotation-equivariant
fields by smooth fields with both constraints preserved. -/

noncomputable section

open Filter Set MeasureTheory Function ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace Cowling.Weak

def shiftedField (b : Field) (y : E 3) : Field :=
  Lp.compMeasurePreserving (fun x => x-y) (measurePreserving_sub_right volume y) b

theorem shiftedField_continuous (b : Field) : Continuous (shiftedField b) := by
  let f : C(E 3 × E 3,E 3) := ⟨fun p => p.2-p.1,continuous_snd.sub continuous_fst⟩
  exact (continuous_const (y := b)).compMeasurePreservingLp f.curry.continuous
    (fun y => measurePreserving_sub_right volume y) (by norm_num)

theorem shiftedField_zero (b : Field) : shiftedField b 0 = b := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving b (measurePreserving_sub_right volume (0 : E 3))] with x hx
  simpa [shiftedField] using hx

/-- A probability average of nearby translates has physical L² error bounded
by the same translation error. The estimate is valid for any representative of the field. -/
theorem probability_translation_error (b : Field) (ν : Measure (E 3)) [IsProbabilityMeasure ν]
    {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ᵐ y ∂ν, ‖shiftedField b y-b‖ ≤ ε) :
    let f := fun x : E 3 => ∫ y, b (x-y) ∂ν
    ∃ hf : MemLp f 2 volume, ‖hf.toLp f-b‖ ≤ ε := by
  let Z := fun (y x : E 3) => b (x-y)-b x
  let k := fun p : E 3 × E 3 => ‖Z p.1 p.2‖^2
  have hm : Measurable (uncurry Z) := ((Lp.stronglyMeasurable b).measurable.comp
    (measurable_snd.sub measurable_fst)).sub ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)
  have hme : Measurable k := hm.norm.pow_const 2
  have hZ (y : E 3) : shiftedField b y-b =ᵐ[volume] Z y := by
    filter_upwards [Lp.coeFn_sub (shiftedField b y) b,Lp.coeFn_compMeasurePreserving b (measurePreserving_sub_right volume y)] with x h₁ h₂
    change shiftedField b y x = _ at h₂
    rw [h₁,Pi.sub_apply,h₂]; rfl
  have hi (y) : Integrable (fun x => k (y,x)) volume := by
    have hz := (memLp_congr_ae (hZ y)).mp (Lp.memLp (shiftedField b y-b))
    exact (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have heq (y) : ∫ x, k (y,x) = ‖shiftedField b y-b‖^2 := by
    rw [←field_energy_integral]
    apply integral_congr_ae
    exact (hZ y).symm.mono (fun x hx => congrArg (fun v => ‖v‖^2) hx)
  have hiK : Integrable k (ν.prod volume) := by
    apply (integrable_prod_iff hme.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hi,?_⟩
    have he' (y) : ∫ x, ‖k (y,x)‖ = ‖shiftedField b y-b‖^2 := by
      simpa only [Real.norm_eq_abs,show ∀ y x, |k (y,x)| = k (y,x) from fun y x => abs_of_nonneg (sq_nonneg _)] using heq y
    simp_rw [he']
    apply (integrable_const (ε^2)).mono' (((shiftedField_continuous b).sub continuous_const).norm.pow 2).aestronglyMeasurable
    filter_upwards [hb] with y hy
    change ‖‖shiftedField b y-b‖^2‖ ≤ ε^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) he).mpr hy
  let G := fun x : E 3 => ∫ y, Z y x ∂ν
  have hGm : Measurable G := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hcv : ConvexOn ℝ univ (fun v : E 3 => ‖v‖^2) := convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2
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
  let f := fun x : E 3 => ∫ y, b (x-y) ∂ν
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
    ‖hmem.toLp f-b‖^2 = ∫ x, ‖G x‖^2 := (field_energy_integral _).symm.trans
      (integral_congr_ae (hfun.mono (fun x hx => congrArg (fun v => ‖v‖^2) hx)))
    _ ≤ ∫ x, ∫ y, k (y,x) ∂ν := integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mp hG) hiK.integral_prod_right hJ
    _ = ∫ y, ‖shiftedField b y-b‖^2 ∂ν :=
      (integral_integral_swap (f := fun y x => k (y,x)) hiK).symm.trans (integral_congr_ae (ae_of_all _ heq))
    _ ≤ ∫ _ : E 3, ε^2 ∂ν := by
      apply integral_mono_ae (hiK.integral_prod_left.congr (ae_of_all _ heq)) (integrable_const _)
      exact hb.mono (fun y hy => (sq_le_sq₀ (norm_nonneg _) he).mpr hy)
    _ = _ := by simp

/-- There are smooth radial probability kernels inside every prescribed ball. -/
theorem exists_radial_kernel (R : ℝ) (hR : 0 < R) :
    ∃ κ : E 3 → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ x, 0 ≤ κ x) ∧
      (∫ x, κ x) = 1 ∧ support κ ⊆ Metric.ball 0 R ∧ ∀ θ x, κ (rotate θ x) = κ x := by
  let g := fun x : E 3 => Real.smoothTransition (1-‖x‖^2/R^2)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have hsup : support g ⊆ Metric.ball 0 R := by
    intro x hx
    have hp : 0 < 1-‖x‖^2/R^2 := lt_of_not_ge (fun h => hx (Real.smoothTransition.zero_of_nonpos h))
    rw [Metric.mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
    have := (div_lt_one (sq_pos_of_pos hR)).mp (show ‖x‖^2/R^2 < 1 by linarith)
    assumption
  have hK := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 3) R) (hsup.trans Metric.ball_subset_closedBall)
  have hi : 0 < ∫ x, g x := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hK
    (fun x => Real.smoothTransition.nonneg _) (x := 0) (by simp [g])
  refine ⟨fun x => g x/(∫ y, g y),hg.div_const _,(by simpa only [div_eq_mul_inv,Pi.mul_def] using (hK.mul_right (f' := fun _ => (∫ y, g y)⁻¹))),fun x => div_nonneg (Real.smoothTransition.nonneg _) hi.le,?_,?_,?_⟩
  · rw [integral_div,div_self hi.ne']
  · intro x hx; exact hsup (fun h => hx (by simp [h]))
  · intro θ x; simp [g,rotate_norm]

/-- The smoothed field uses a scalar spatial kernel acting by vector multiplication. -/
def smoothField (κ : E 3 → ℝ) (b : Field) := convolution (b : E 3 → E 3) κ (lsmul ℝ ℝ).flip volume

/-- Reflection and translation turn the scalar kernel into a compact physical test. -/
def reflectedKernelTest {κ : E 3 → ℝ} (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    (x : E 3) : Test ℝ := by
  let τ : E 3 ≃ₜ E 3 := {
    toFun := fun y => x-y
    invFun := fun y => x-y
    left_inv := fun y => sub_sub_cancel x y
    right_inv := fun y => sub_sub_cancel x y
    continuous_toFun := continuous_const.sub continuous_id
    continuous_invFun := continuous_const.sub continuous_id }
  exact ⟨κ ∘ τ,hk.comp (contDiff_const.sub contDiff_id),hK.comp_homeomorph τ,subset_univ _⟩

theorem reflectedKernelTest_partial {κ : E 3 → ℝ} (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    (x y : E 3) (i : Fin 3) : spatialPartial i (reflectedKernelTest hk hK x) y = -spatialPartial i κ (x-y) := by
  have h := ((hk.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv
  change fderiv ℝ (reflectedKernelTest hk hK x : E 3 → ℝ) y = _ at h
  simp [spatialPartial,h]

theorem smoothField_partial (b : Field) {κ : E 3 → ℝ} (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    (x : E 3) (i j : Fin 3) :
    Integrable (fun y => spatialPartial i κ (x-y)*b y j) ∧
    spatialPartial i (fun y => smoothField κ b y j) x = ∫ y, spatialPartial i κ (x-y)*b y j := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] E 3 →L[ℝ] E 3).flip
  have hloc := (Lp.memLp b).locallyIntegrable (by norm_num)
  have hfd := hK.hasFDerivAt_convolution_right L hloc (hk.of_le (by norm_num)) x
  have hkc := hk.continuous_fderiv (by simp)
  have hdi : Integrable (fun y => spatialPartial i κ (x-y) • b y) :=
    (hK.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))).convolutionExists_right L hloc
      (hkc.clm_apply continuous_const) x
  let Pi : E 3 →L[ℝ] ℝ := EuclideanSpace.proj j
  refine ⟨Pi.integrable_comp hdi,?_⟩
  have h := (Pi.hasFDerivAt.comp x hfd).fderiv
  change fderiv ℝ (fun y => smoothField κ b y j) x = _ at h
  rw [spatialPartial,h,ContinuousLinearMap.comp_apply,convolution_precompR_apply L hloc (hK.fderiv ℝ) hkc]
  exact (Pi.integral_comp_comm hdi).symm

/-- A constant direction lifts a compact scalar test into a compact vector test. -/
def directedTest (φ : Test ℝ) (e : E 3) : Test (E 3) :=
  ⟨fun y => φ y • e,φ.contDiff.smul contDiff_const,
    φ.hasCompactSupport.comp_left (g := fun k : ℝ => k • e) (zero_smul ℝ e),subset_univ _⟩

/-- Every component of the curl of a mollified field is determined by a physical
test supported in the translated reflected kernel. -/
theorem mollified_curl_pair (b : Field) {κ : E 3 → ℝ} (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    (x : E 3) (i : Fin 3) :
    curl3 (smoothField κ b) x i =
      ∫ y, inner ℝ (b y) (curl3 (directedTest (reflectedKernelTest hk hK x) (EuclideanSpace.single i 1)) y) := by
  let φ := reflectedKernelTest hk hK x
  let e := EuclideanSpace.single (𝕜 := ℝ) i 1
  let V := directedTest φ e
  let a : Fin 3 → Fin 3 := ![1,2,0]
  let d : Fin 3 → Fin 3 := ![2,0,1]
  have hV (k j : Fin 3) (y : E 3) :
      spatialPartial k (fun z => V z j) y = -spatialPartial k κ (x-y)*e j := by
    change spatialPartial k (fun z => φ z*e j) y = _
    rw [spatialPartial,fderiv_mul_const (φ.contDiff.differentiable (by simp) y)]
    change (e j)*spatialPartial k φ y = _
    rw [show spatialPartial k φ y = _ from reflectedKernelTest_partial hk hK x y k,mul_comm]
  have hcurl : curl3 (smoothField κ b) x i =
      spatialPartial (a i) (fun y => smoothField κ b y (d i)) x-
      spatialPartial (d i) (fun y => smoothField κ b y (a i)) x := by fin_cases i <;> rfl
  rw [hcurl,(smoothField_partial b hk hK x (a i) (d i)).2,(smoothField_partial b hk hK x (d i) (a i)).2,
    ←integral_sub (smoothField_partial b hk hK x (a i) (d i)).1 (smoothField_partial b hk hK x (d i) (a i)).1]
  apply integral_congr_ae
  filter_upwards with y
  change _ = inner ℝ (b y) (curl3 V y)
  rw [inner_eq_dot,dot,Fin.sum_univ_three]
  unfold curl3
  simp only [hV]
  fin_cases i <;> simp [a,d,e,EuclideanSpace.single] <;> ring

/-- Convolution commutes with the full physical distributional curl, including
when the original current has different traces at a conductor interface. -/
theorem smoothField_curl {G : Set (E 3)} {b j : Field} (hg : CurlGraph G b j)
    {κ : E 3 → ℝ} (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) (x : E 3) :
    curl3 (smoothField κ b) x = smoothField κ j x := by
  ext i
  rw [mollified_curl_pair b hk hK,hg.curl_eq]
  let P : E 3 →L[ℝ] ℝ := EuclideanSpace.proj i
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] E 3 →L[ℝ] E 3).flip
  have hi := hK.convolutionExists_right L ((Lp.memLp j).locallyIntegrable (by norm_num)) hk.continuous x
  calc
    _ = ∫ y, P (κ (x-y) • j y) := by
      apply integral_congr_ae; filter_upwards with y
      change inner ℝ (j y) (κ (x-y) • EuclideanSpace.single i 1) = κ (x-y)*j y i
      rw [real_inner_smul_right,real_inner_comm,←EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_inner]
    _ = _ := P.integral_comp_comm hi

/-- Differentiating a convolution and testing the original field with the
reflected kernel shows that its smooth approximation has pointwise zero divergence. -/
theorem convolution_solenoidal (b : Field) (hdiv : Solenoidal b) {κ : E 3 → ℝ}
    (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) :
    ∀ x, divergence (smoothField κ b) x = 0 := by
  intro x
  let φ := reflectedKernelTest hk hK x
  change (∑ i, spatialPartial i (fun y => smoothField κ b y i) x) = 0
  simp_rw [fun i => (smoothField_partial b hk hK x i i).2]
  rw [←integral_finsetSum _ (fun i _ => (smoothField_partial b hk hK x i i).1)]
  have he : (fun y => ∑ i : Fin 3, spatialPartial i κ (x-y)*b y i) =
      fun y => -inner ℝ (b y) (gradient φ y) := by
    funext y
    rw [inner_eq_dot,dot,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    change _ = -(b y i*spatialPartial i φ y)
    rw [show spatialPartial i φ y = _ from reflectedKernelTest_partial hk hK x y i]; ring
  rw [he,integral_neg,hdiv,neg_zero]

/-- Rotating the convolution variable preserves volume. A radial smoothing
kernel therefore converts almost-everywhere axial symmetry to symmetry at every point. -/
theorem convolution_equivariant (b : Field) (hrot : Axisymmetric b) {κ : E 3 → ℝ}
    (hk : Continuous κ) (hK : HasCompactSupport κ) (hr : ∀ θ x, κ (rotate θ x) = κ x) :
    let f := convolution (b : E 3 → E 3) κ (lsmul ℝ ℝ).flip volume
    ∀ θ x, f (rotate θ x) = rotate θ (f x) := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] E 3 →L[ℝ] E 3).flip
  dsimp only
  intro θ x
  let T := axialRotation θ
  have hm := T.toHomeomorph.measurableEmbedding
  have hi := hK.convolutionExists_right L ((Lp.memLp b).locallyIntegrable (by norm_num)) hk x
  change (∫ y, κ (T x-y) • b y) = T (∫ y, κ (x-y) • b y)
  rw [←(axialRotation_preserves_volume θ).integral_comp hm (fun y => κ (T x-y) • b y)]
  have hi₁ : Integrable (fun y => κ (x-y) • b y) := hi
  have hcomm := T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi₁
  change (∫ y, T (κ (x-y) • b y)) = T (∫ y, κ (x-y) • b y) at hcomm
  rw [←hcomm]
  apply integral_congr_ae
  filter_upwards [hrot θ] with y hy
  change κ (T x-T y) • b (rotate θ y) = T (κ (x-y) • b y)
  rw [←map_sub,hy,map_smul]
  change κ (rotate θ (x-y)) • _ = κ (x-y) • _
  rw [hr]; rfl

/-- Translation continuity gives a radius which works for every nonnegative
smooth probability kernel supported in that ball. The same kernel can thus
approximate the magnetic field and its current in their physical norms. -/
theorem smoothField_approximation_radius (b : Field) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (κ : E 3 → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ → (∀ x, 0 ≤ κ x) →
      (∫ x, κ x) = 1 → support κ ⊆ Metric.ball 0 δ →
      ∃ hf : MemLp (smoothField κ b) 2 volume, ‖hf.toLp _-b‖ ≤ ε := by
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp ((shiftedField_continuous b).continuousAt (x := 0)) ε he
  refine ⟨δ,hδ,?_⟩
  intro κ hk hK hpos hint hsup
  let ν := (volume : Measure (E 3)).withDensity (fun y => ENNReal.ofReal (κ y))
  have hm : Measurable (fun y => ENNReal.ofReal (κ y)) := ENNReal.measurable_ofReal.comp hk.continuous.measurable
  have : IsProbabilityMeasure ν := by
    constructor
    change (volume.withDensity (fun y => ENNReal.ofReal (κ y))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (hk.continuous.integrable_of_hasCompactSupport hK) (ae_of_all _ hpos),
      hint,ENNReal.ofReal_one]
  have hb : ∀ᵐ y ∂ν, ‖shiftedField b y-b‖ ≤ ε := by
    apply (ae_withDensity_iff hm).mpr
    filter_upwards with y hy
    have hs := hsup (show y ∈ support κ from fun h => hy (by simp [h]))
    have h := (ht hs).le
    rwa [shiftedField_zero,dist_eq_norm] at h
  obtain ⟨hf,he'⟩ := probability_translation_error b ν he.le hb
  let f := convolution (b : E 3 → E 3) κ (lsmul ℝ ℝ).flip volume
  have heq : (fun x : E 3 => ∫ y, b (x-y) ∂ν) = f := by
    funext x
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hpos _)]
    exact (convolution_eq_swap (L := (lsmul ℝ ℝ).flip) (f := (b : E 3 → E 3)) (g := κ)).symm
  have hf' : MemLp f 2 volume := heq ▸ hf
  refine ⟨hf',?_⟩
  change ‖hf'.toLp f-b‖ ≤ ε
  rw [←hf.toLp_congr hf' (ae_of_all _ (congrFun heq))]
  exact he'

/-- Any axisymmetric distributionally solenoidal L² field has smooth equivariant
and pointwise solenoidal approximants within every prescribed physical L² tolerance. -/
theorem smooth_solenoidal_approximation (b : Field) (ha : Axisymmetric b) (hd : Solenoidal b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (f : E 3 → E 3) (hf : MemLp f 2 volume), ContDiff ℝ ∞ f ∧
      (∀ θ x, f (rotate θ x) = rotate θ (f x)) ∧ (∀ x, divergence f x = 0) ∧ ‖hf.toLp f-b‖ < ε := by
  obtain ⟨δ,hδ,happrox⟩ := smoothField_approximation_radius b (half_pos he)
  obtain ⟨κ,hk,hK,hpos,hint,hsup,hrot⟩ := exists_radial_kernel δ hδ
  obtain ⟨hf,he'⟩ := happrox κ hk hK hpos hint hsup
  exact ⟨smoothField κ b,hf,hK.contDiff_convolution_right _ ((Lp.memLp b).locallyIntegrable (by norm_num)) hk,
    convolution_equivariant b ha hk.continuous hK hrot,convolution_solenoidal b hd hk hK,he'.trans_lt (half_lt_self he)⟩

end Cowling.Weak
