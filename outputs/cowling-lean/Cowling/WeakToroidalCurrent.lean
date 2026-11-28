module

public import Cowling.WeakFieldRecovery
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! The axial curl controls the singular angular energy of the toroidal field. -/

noncomputable section

open Filter Set MeasureTheory Function
open scoped ContDiff Topology ENNReal

namespace Cowling.Weak

/-- Horizontal dilation fixes height and multiplies both horizontal coordinates by the same factor. -/
def horizontalDilation (a : ℝ) (x : E 3) : E 3 := !₂[a*x 0,a*x 1,x 2]

/-- This is the physical toroidal field divided by the cylindrical radius. -/
def angularCoefficient (x b : E 3) : ℝ := toroidalAmplitude x b/rhoSquared3 x

/-- Differentiating axial equivariance gives the full infinitesimal rotation law. -/
theorem infinitesimal_rotation {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (x : E 3) (i : Fin 3) :
    -x 1*spatialPartial 0 (fun y => f y i) x+x 0*spatialPartial 1 (fun y => f y i) x =
      (![-f x 1,f x 0,0] : Fin 3 → ℝ) i := by
  let e (i : Fin 3) : E 3 := EuclideanSpace.single i 1
  have hθ (v : E 3) : HasDerivAt (fun θ => rotate θ v) (-(v 1) • e 0+v 0 • e 1) 0 := by
    have h₀ := ((Real.hasDerivAt_cos 0).mul_const (v 0)).sub ((Real.hasDerivAt_sin 0).mul_const (v 1))
    have h₁ := ((Real.hasDerivAt_sin 0).mul_const (v 0)).add ((Real.hasDerivAt_cos 0).mul_const (v 1))
    have heq : (fun θ => rotate θ v) = fun θ => (Real.cos θ*v 0-Real.sin θ*v 1) • e 0+
        (Real.sin θ*v 0+Real.cos θ*v 1) • e 1+v 2 • e 2 := by
      funext θ; ext j; fin_cases j <;> simp [rotate,e,EuclideanSpace.single]
    rw [heq]
    simpa using (((h₀.smul_const (e 0)).add (h₁.smul_const (e 1))).add_const (v 2 • e 2))
  let Pi : E 3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := ((Pi.differentiable.comp hf) _).hasFDerivAt.comp_hasDerivAt 0 (hθ x)
  have hcomp : (fun θ => Pi (f (rotate θ x))) = fun θ => Pi (rotate θ (f x)) := funext (fun θ => congrArg Pi (ha θ x))
  change HasDerivAt (fun θ => Pi (f (rotate θ x))) _ 0 at hd
  rw [hcomp] at hd
  have he := hd.unique (Pi.hasFDerivAt.comp_hasDerivAt 0 (hθ (f x)))
  have h0 : rotate 0 x = x := by ext j; fin_cases j <;> simp [rotate]
  change (fderiv ℝ (fun y => f y i) (rotate 0 x)) (-(x 1) • e 0+x 0 • e 1) = _ at he
  rw [h0,map_add,map_smul,map_smul] at he
  calc
    _ = Pi (-(f x 1) • e 0+f x 0 • e 1) := he
    _ = _ := by fin_cases i <;> simp [Pi,e,EuclideanSpace.single]

/-- Circular symmetry and Stokes' formula along a horizontal ray identify the
angular coefficient with a radial average of the physical vertical current. -/
theorem smooth_angular_coefficient {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (x : E 3) (hx : rhoSquared3 x ≠ 0) :
    angularCoefficient x (f x) = ∫ a in Icc (0:ℝ) 1, a*curl3 f (horizontalDilation a x) 2 := by
  let X := fun a => horizontalDilation a x
  let c := fun a => x 0*f (X a) 1-x 1*f (X a) 0
  let e (i : Fin 3) : E 3 := EuclideanSpace.single i 1
  have hX (a) : HasDerivAt X (x 0 • e 0+x 1 • e 1) a := by
    have he : X = fun a => (a*x 0) • e 0+(a*x 1) • e 1+x 2 • e 2 := by
      funext a; ext j; fin_cases j <;> simp [X,horizontalDilation,e,EuclideanSpace.single]
    rw [he]; simpa using (((((hasDerivAt_id' a).mul_const (x 0)).smul_const (e 0)).add
      (((hasDerivAt_id' a).mul_const (x 1)).smul_const (e 1))).add_const (x 2 • e 2))
  have hD (i : Fin 3) (a) : HasDerivAt (fun a => f (X a) i)
      (x 0*spatialPartial 0 (fun y => f y i) (X a)+x 1*spatialPartial 1 (fun y => f y i) (X a)) a := by
    have h := (((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp hf).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a (hX a)
    simpa [e,spatialPartial,comp_def,smul_eq_mul] using h
  have hder (a : ℝ) : HasDerivAt (fun s => s*c s) (rhoSquared3 x*(a*curl3 f (X a) 2)) a := by
    have h := (hasDerivAt_id' a).fun_mul (((hD 1 a).const_mul (x 0)).sub ((hD 0 a).const_mul (x 1)))
    convert! h using 1
    have h₀ := infinitesimal_rotation (hf.differentiable (by simp)) ha (X a) 0
    have h₁ := infinitesimal_rotation (hf.differentiable (by simp)) ha (X a) 1
    change -(a*x 1)*_+(a*x 0)*_ = -f (X a) 1 at h₀
    change -(a*x 1)*_+(a*x 0)*_ = f (X a) 0 at h₁
    dsimp only [c,rhoSquared3]
    change _*((a)*(spatialPartial 0 (fun y => f y 1) (X a)-spatialPartial 1 (fun y => f y 0) (X a))) = _
    simp only [Pi.sub_apply,one_mul] at *
    linarith only [congrArg (fun s => x 0*s) h₀,congrArg (fun s => x 1*s) h₁]
  have hc (i j : Fin 3) : Continuous (spatialPartial j (fun y => f y i)) :=
    ((((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp hf).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hcX : Continuous X := continuous_iff_continuousAt.mpr (fun a => (hX a).continuousAt)
  have hi : Continuous (fun a => rhoSquared3 x*(a*curl3 f (X a) 2)) :=
    continuous_const.mul (continuous_id.mul (((hc 1 0).sub (hc 0 1)).comp hcX))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun a _ => hder a)
    (hi.intervalIntegrable _ _)
  have h1 : X 1 = x := by ext i; fin_cases i <;> simp [X,horizontalDilation]
  rw [intervalIntegral.integral_const_mul,one_mul,zero_mul,sub_zero] at h
  dsimp only [c] at h
  rw [h1] at h
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,angularCoefficient]
  apply (div_eq_iff hx).mpr
  simpa only [mul_comm,toroidalAmplitude] using h.symm

/-- Horizontal area scales by the square of the dilation factor. Multiplication
by that factor preserves the full three-dimensional L² energy of a scalar field. -/
theorem dilation_lintegral (a : ℝ) (ha : 0 < a) {g : E 3 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (a^2)*g (horizontalDilation a x)) = ∫⁻ x, g x := by
  let Q := fun p : ℝ × (ℝ × ℝ) => (!₂[p.2.1,p.2.2,p.1] : E 3)
  have hQ : Measurable Q := by
    unfold Q; fun_prop
  have hback (x : E 3) : Q (x 2,(x 0,x 1)) = x := by ext i; fin_cases i <;> rfl
  let H := fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (a^2)*g (Q (p.1,a • p.2))
  have hmap : Measurable (fun p : ℝ × (ℝ × ℝ) => (p.1,a • p.2)) := (continuous_fst.prodMk (continuous_snd.const_smul a)).measurable
  have hH : Measurable H := measurable_const.mul (hg.comp (hQ.comp hmap))
  have h₁ := heightCartesian_volume.lintegral_comp hH
  have h₂ := heightCartesian_volume.lintegral_comp (hg.comp hQ)
  change (∫⁻ x, ENNReal.ofReal (a^2)*g (horizontalDilation a x)) = ∫⁻ p, H p at h₁
  simp only [comp_apply,hback] at h₂
  rw [h₁,h₂,Measure.volume_eq_prod,lintegral_prod H hH.aemeasurable,
    lintegral_prod (fun p => g (Q p)) (hg.comp hQ).aemeasurable]
  apply lintegral_congr
  intro z
  let f := fun p : ℝ × ℝ => g (Q (z,p))
  have hm : Measurable f := hg.comp (hQ.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (a^2)*f (a • p)) = ∫⁻ p, f p
  have hsm : Measurable (fun p : ℝ × ℝ => a • p) := (continuous_id.const_smul a).measurable
  have hfm : Measurable (fun p : ℝ × ℝ => f (a • p)) := hm.comp hsm
  rw [lintegral_const_mul _ hfm,
    ←lintegral_map hm hsm,Measure.map_addHaar_smul volume ha.ne',
    lintegral_smul_measure]
  simp [Module.finrank_prod,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a)),smul_eq_mul,
    ←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg a),ha.ne']

/-- The ray average gains exactly the factor needed to compensate for horizontal
area dilation. It is a contraction from the physical scalar L² space to itself. -/
theorem angular_average_bound {g : E 3 → ℝ} (hm : Measurable g) (hg : MemLp g 2 volume) :
    let q := fun x : E 3 => ∫ a in Icc (0:ℝ) 1, a*g (horizontalDilation a x)
    ∃ hq : MemLp q 2 volume, ‖hq.toLp q‖ ≤ ‖hg.toLp g‖ := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  let v := fun p : ℝ × E 3 => p.1*g (horizontalDilation p.1 p.2)
  let q := fun x : E 3 => ∫ a, v (a,x) ∂μ
  have hv : Measurable v := measurable_fst.mul (hm.comp (by unfold horizontalDilation; fun_prop))
  have hqm : Measurable q := hv.stronglyMeasurable.integral_prod_left'.measurable
  have hi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  let k := fun p => (v p)^2
  have hk : Measurable k := hv.pow_const 2
  have hid (a : ℝ) (ha : 0 < a) :
      (∫⁻ x, ENNReal.ofReal (k (a,x))) = ∫⁻ x, ENNReal.ofReal (g x^2) := by
    have he (x : E 3) : ENNReal.ofReal (k (a,x)) = ENNReal.ofReal (a^2)*ENNReal.ofReal (g (horizontalDilation a x)^2) := by
      dsimp [k,v]; rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [he]
    exact dilation_lintegral a ha (ENNReal.measurable_ofReal.comp (hm.pow_const 2))
  have ha : ∀ᵐ a ∂μ, 0 < a := by
    have hne : ∀ᵐ a : ℝ, a ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hne]
      with a ha hne using lt_of_le_of_ne ha.1 hne.symm
  have hall : (∫⁻ p, ENNReal.ofReal (k p) ∂μ.prod volume) = ∫⁻ x, ENNReal.ofReal (g x^2) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (k p)) (ENNReal.measurable_ofReal.comp hk).aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, (∫⁻ x, ENNReal.ofReal (g x^2)) ∂μ := lintegral_congr_ae (ha.mono hid)
      _ = _ := by simp
  have hki : Integrable k (μ.prod volume) := by
    refine ⟨hk.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun p => sq_nonneg (v p))),hall]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg (g x)))).mp hi.hasFiniteIntegral
  have hJ : ∀ᵐ x ∂volume, q x^2 ≤ ∫ a, k (a,x) ∂μ := by
    filter_upwards [hki.prod_left_ae] with x hx
    have he : MemLp (fun a => v (a,x)) 2 μ := (memLp_two_iff_integrable_sq
      (hv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hx
    have hcv := (even_two.convexOn_pow (𝕜 := ℝ))
    exact hcv.map_integral_le ((continuous_id.pow 2).continuousOn) isClosed_univ
      (ae_of_all _ (fun _ => mem_univ _)) (he.integrable (by norm_num)) hx
  have hq : MemLp q 2 volume := by
    apply (memLp_two_iff_integrable_sq hqm.aestronglyMeasurable).mpr
    apply hki.integral_prod_right.mono' (hqm.pow_const 2).aestronglyMeasurable
    filter_upwards [hJ] with x hx
    change ‖q x^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hx
  have hnorm (f : E 3 → ℝ) (hf : MemLp f 2 volume) : ‖hf.toLp f‖^2 = ∫ x, f x^2 :=
    (real_L2_norm_sq _).trans (integral_congr_ae (hf.coeFn_toLp.mono (fun x hx => congrArg (fun r : ℝ => r^2) hx)))
  refine ⟨hq,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  change ‖hq.toLp q‖^2 ≤ _
  rw [hnorm,hnorm]
  calc
    _ ≤ ∫ x, ∫ a, k (a,x) ∂μ := integral_mono_ae ((memLp_two_iff_integrable_sq hqm.aestronglyMeasurable).mp hq) hki.integral_prod_right hJ
    _ = ∫ p, k p ∂μ.prod volume := (integral_prod_symm k hki).symm
    _ = _ := by
      apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun p => sq_nonneg (v p))) (integral_nonneg (fun x => sq_nonneg (g x)))).mp
      rwa [ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ (fun p => sq_nonneg (v p))),
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => sq_nonneg (g x)))]

/-- Smooth fields approximate a graph pair in the whole-space curl norm and
satisfy the full curl identity pointwise. -/
theorem approximate_solenoidal_field_and_curl {G : Set (E 3)} {b j : Field} (hg : CurlGraph G b j) (ha : Axisymmetric b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (f l : E 3 → E 3) (hf : MemLp f 2 volume) (hl : MemLp l 2 volume),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ l ∧ (∀ θ x, f (rotate θ x) = rotate θ (f x)) ∧
      (∀ x, divergence f x = 0) ∧ (∀ x, curl3 f x = l x) ∧ ‖hf.toLp f-b‖ ≤ ε ∧ ‖hl.toLp l-j‖ ≤ ε := by
  obtain ⟨r,hr,hb⟩ := smoothField_approximation_radius b he
  obtain ⟨s,hs,hj⟩ := smoothField_approximation_radius j he
  obtain ⟨κ,hk,hK,hpos,hunit,hsup,hrot⟩ := exists_radial_kernel _ (lt_min hr hs)
  obtain ⟨hf,hf'⟩ := hb κ hk hK hpos hunit (hsup.trans (Metric.ball_subset_ball (min_le_left _ _)))
  obtain ⟨hl,hl'⟩ := hj κ hk hK hpos hunit (hsup.trans (Metric.ball_subset_ball (min_le_right _ _)))
  have hsm (v : Field) : ContDiff ℝ ∞ (smoothField κ v) :=
    hK.contDiff_convolution_right _ ((Lp.memLp v).locallyIntegrable (by norm_num)) hk
  exact ⟨_,_,hf,hl,hsm _,hsm _,convolution_equivariant b ha hk.continuous hK hrot,
    convolution_solenoidal b hg.solenoidal hk hK,smoothField_curl hg hk hK,hf',hl'⟩

theorem approximate_toroidal_current {G : Set (E 3)} {b j : Field} (hg : CurlGraph G b j) (ha : Axisymmetric b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (f l : E 3 → E 3) (hf : MemLp f 2 volume) (hl : MemLp l 2 volume),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ l ∧ (∀ θ x, f (rotate θ x) = rotate θ (f x)) ∧
      (∀ x, curl3 f x = l x) ∧ ‖hf.toLp f-b‖ ≤ ε ∧ ‖hl.toLp l-j‖ ≤ ε := by
  obtain ⟨f,l,hf,hl,hs,hls,hr,_,hc,hb,hj⟩ := approximate_solenoidal_field_and_curl hg ha he
  exact ⟨f,l,hf,hl,hs,hls,hr,hc,hb,hj⟩

theorem angularCoefficient_measurable {f : E 3 → E 3} (hf : Measurable f) :
    Measurable (fun x => angularCoefficient x (f x)) := by
  have h (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.measurable.comp hf
  unfold angularCoefficient toroidalAmplitude rhoSquared3
  exact (((by fun_prop : Measurable fun x : E 3 => x 0).mul (h 1)).sub
    ((by fun_prop : Measurable fun x : E 3 => x 1).mul (h 0))).div (by fun_prop)

/-- The vertical physical current controls the singular toroidal term with
coefficient one throughout the conductor and vacuum. -/
theorem toroidal_angular_current_bound {G : Set (E 3)} {b j : Field} (hg : CurlGraph G b j) (ha : Axisymmetric b) :
    ∃ q : ScalarField, (q =ᵐ[volume] fun x => angularCoefficient x (b x)) ∧
      ‖q‖ ≤ ‖physicalComponent 2 j‖ := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hep (n) : 0 < ε n := by dsimp [ε]; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f l hf hl hfs hls hrot hcurl hb hj using (fun n => approximate_toroidal_current hg ha (hep n))
  let F := fun n => (hf n).toLp (f n)
  let J := fun n => (hl n).toLp (l n)
  have hcF : Tendsto F atTop (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb he0)
  have hcJ : Tendsto J atTop (𝓝 j) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hj he0)
  let q := fun (n : ℕ) (x : E 3) => angularCoefficient x (f n x)
  let Q := fun x : E 3 => angularCoefficient x (b x)
  have hbound (n) : ∃ hq : MemLp (q n) 2 volume, ‖hq.toLp (q n)‖ ≤ ‖physicalComponent 2 (J n)‖ := by
    let C := physicalComponent 2 (J n)
    have hC : C =ᵐ[volume] fun x => l n x 2 := by
      filter_upwards [physicalComponent_ae 2 (J n),(hl n).coeFn_toLp] with x hc h
      change J n x = _ at h; rw [hc,h]
    have hm := (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).continuous.measurable.comp (hls n).continuous.measurable
    have hg' := (memLp_congr_ae hC).mp (Lp.memLp C)
    obtain ⟨hv,hv'⟩ := angular_average_bound hm hg'
    have hEq : q n =ᵐ[volume] fun x => ∫ a in Icc (0:ℝ) 1, a*l n (horizontalDilation a x) 2 := by
      filter_upwards [radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx
      have hp : 0 < Real.sqrt (rhoSquared3 x) := hx
      have h := smooth_angular_coefficient (hfs n) (hrot n) x (Real.sqrt_pos.mp hp).ne'
      simpa only [hcurl n] using h
    let hq := (memLp_congr_ae hEq).mpr hv
    have hto : hg'.toLp _ = C := Lp.ext (hg'.coeFn_toLp.trans hC.symm)
    refine ⟨hq,?_⟩
    rw [hq.toLp_congr hv hEq]
    exact hv'.trans_eq (congrArg norm hto)
  choose hq hn using hbound
  obtain ⟨m,hmo,hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hcF).exists_seq_tendsto_ae
  have hQm : AEStronglyMeasurable Q volume := (angularCoefficient_measurable (Lp.stronglyMeasurable b).measurable).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂volume, Tendsto (fun n => q (m n) x) atTop (𝓝 (Q x)) := by
    filter_upwards [hsub,ae_all_iff.mpr (fun n => (hf (m n)).coeFn_toLp)] with x hx hy
    have hc : Continuous (angularCoefficient x) := by unfold angularCoefficient toroidalAmplitude; fun_prop
    exact (hc.tendsto _).comp (hx.congr (fun n => hy n))
  have hlow := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun n => (hq (m n)).aestronglyMeasurable) Q hQm hpoint
  have hlim : Tendsto (fun n => ENNReal.ofReal ‖physicalComponent 2 (J (m n))‖) atTop (𝓝 (ENNReal.ofReal ‖physicalComponent 2 j‖)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((physicalComponent 2).continuous.tendsto _).comp (hcJ.comp hmo.tendsto_atTop)).norm
  have hle : eLpNorm Q 2 volume ≤ ENNReal.ofReal ‖physicalComponent 2 j‖ := by
    apply hlow.trans
    rw [←hlim.liminf_eq]
    apply liminf_le_liminf
    · filter_upwards with n
      rw [←Lp.enorm_toLp (hq (m n)),←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hn (m n))
    · exact isBounded_ge_of_bot
    · exact isCobounded_ge_of_top
  have hmem : MemLp Q 2 volume := hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem.toLp Q,hmem.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Rotation symmetry is preserved by linear combinations in physical L². -/
def axisymmetricSubmodule : Submodule ℝ Field where
  carrier := {b | Axisymmetric b}
  zero_mem' := by
    intro θ
    have h := Lp.coeFn_zero (E 3) 2 (volume : Measure (E 3))
    filter_upwards [h,(axialRotation_preserves_volume θ).quasiMeasurePreserving.ae h] with x hx hy
    change (0 : Field) (rotate θ x) = axialRotation θ ((0 : Field) x)
    rw [hy,hx]; exact (map_zero (axialRotation θ)).symm
  add_mem' := by
    intro b d hb hd θ
    have h := Lp.coeFn_add b d
    filter_upwards [h,(axialRotation_preserves_volume θ).quasiMeasurePreserving.ae h,hb θ,hd θ]
      with x hx hy h₁ h₂
    change (b+d) (rotate θ x) = axialRotation θ ((b+d) x)
    rw [hx,hy,Pi.add_apply,Pi.add_apply,map_add,h₁,h₂]
    rfl
  smul_mem' := by
    intro k b hb θ
    have h := Lp.coeFn_smul k b
    filter_upwards [h,(axialRotation_preserves_volume θ).quasiMeasurePreserving.ae h,hb θ]
      with x hx hy h₁
    change (k • b) (rotate θ x) = axialRotation θ ((k • b) x)
    rw [hx,hy,Pi.smul_apply,Pi.smul_apply,map_smul,h₁]
    rfl

/-- A single bounded operator of the vertical current recovers the angular
coefficient of every axisymmetric member of the conductor curl graph. -/
theorem angular_current_operator (G : Set (E 3)) :
    ∃ L : ScalarField →L[ℝ] ScalarField, ‖L‖ ≤ 1 ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b →
      L (physicalComponent 2 j) =ᵐ[volume] fun x => angularCoefficient x (b x) := by
  let S := (curlGraphSubmodule G) ⊓ axisymmetricSubmodule.comap (LinearMap.fst ℝ Field Field)
  have hex (p : S) := toroidal_angular_current_bound (G := G) (b := p.val.1) (j := p.val.2) p.property.1 p.property.2
  choose q hq hn using hex
  let A := (physicalComponent 2).toLinearMap.comp ((LinearMap.snd ℝ Field Field).comp S.subtype)
  let Q : S →ₗ[ℝ] ScalarField := {
    toFun := q
    map_add' := by
      intro p v
      apply Lp.ext
      filter_upwards [hq (p+v),hq p,hq v,Lp.coeFn_add (q p) (q v),Lp.coeFn_add p.val.1 v.val.1]
        with x h hp hv hs ha
      change q (p+v) x = angularCoefficient x ((p.val.1+v.val.1) x) at h
      rw [h,hs,ha,Pi.add_apply,Pi.add_apply,hp,hv]
      simp [angularCoefficient,toroidalAmplitude]; ring
    map_smul' := by
      intro k p
      apply Lp.ext
      filter_upwards [hq (k • p),hq p,Lp.coeFn_smul k (q p),Lp.coeFn_smul k p.val.1] with x h hp hs ha
      change q (k • p) x = (k • q p) x
      change q (k • p) x = angularCoefficient x ((k • p.val.1) x) at h
      rw [h,hs,ha,Pi.smul_apply,Pi.smul_apply,hp]
      simp [angularCoefficient,toroidalAmplitude]; ring }
  obtain ⟨L,hL,he⟩ := exists_test_contraction A Q hn
  refine ⟨L,hL,?_⟩
  intro b j hg ha
  let p : S := ⟨(b,j),hg,ha⟩
  have h : L (physicalComponent 2 j) = q p := he p
  rw [h]
  exact hq p

/-- The angular coefficient has a Bochner square-integrable trajectory on each
finite interval of symmetry. Its space-time energy is bounded by the energy of
the vertical physical current on the same interval. -/
theorem solution_angular_spacetime_estimate {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {T : ℝ} (hT : 0 < T) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 T)
    ∃ Q : ℝ → ScalarField, MemLp Q 2 μ ∧
      (∀ᵐ t ∂μ, Axisymmetric (B t) → Q t =ᵐ[volume] fun x => angularCoefficient x (B t x)) ∧
      (∫ t, ‖Q t‖^2 ∂μ) ≤ ∫ t, ‖physicalComponent 2 (J t)‖^2 ∂μ := by
  obtain ⟨L,hL,hpoint⟩ := angular_current_operator G
  let Z := fun t => physicalComponent 2 (J t)
  let Q := fun t => L (Z t)
  have hZ := (sol.currentL2 T hT).continuousLinearMap_comp (physicalComponent 2)
  have hQ := hZ.continuousLinearMap_comp L
  refine ⟨Q,hQ,?_,?_⟩
  · have hμ := Measure.restrict_mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ h => h.1) (le_refl (volume : Measure ℝ))
    filter_upwards [ae_mono hμ sol.graph] with t ht using hpoint ht
  · apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).mp hQ)
      ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ)
    filter_upwards with t
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    exact (L.le_opNorm (Z t)).trans (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (Z t)))

end Cowling.Weak
