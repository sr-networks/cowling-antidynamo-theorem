module

public import Cowling.WeakLocalCurl
public import Cowling.WeakStreamPrimitive
public import Cowling.WeakRotationCovariance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal
namespace Cowling.Weak

/-- Integration of a scalar in cylindrical coordinates includes the full
azimuthal factor and the radial Jacobian. -/
theorem cylindrical_scalar_integral {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    (∫ x : E 3, F (radiusHeight x)) = 2*Real.pi*(∫ p in meridianHalf, p.1*F p) := by
  rw [←integral_map radiusHeight_continuous.measurable.aemeasurable hF.aestronglyMeasurable,
    radiusHeight_volume_map,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1)
      (ENNReal.measurable_ofReal.comp measurable_fst) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi),smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with p hp
  rw [ENNReal.toReal_ofReal (show 0 ≤ p.1 from le_of_lt hp),smul_eq_mul]

/-- The weighted integral on a measurable part of the half-plane is bounded
by the full three-dimensional integral of the nonnegative physical scalar. -/
theorem cylindrical_set_integral_le {F : ℝ × ℝ → ℝ} (hF : Measurable F) (h₀ : ∀ p, 0 ≤ F p)
    (hi : Integrable (fun x : E 3 => F (radiusHeight x))) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hs : S ⊆ meridianHalf) :
    2*Real.pi*(∫ p in S, p.1*F p) ≤ ∫ x : E 3, F (radiusHeight x) := by
  have he : (∫ p in meridianHalf, p.1*(S.indicator F p)) = ∫ p in S, p.1*F p := by
    have h (p : ℝ × ℝ) : p.1*(S.indicator F p) = S.indicator (fun y => y.1*F y) p := by
      by_cases hp : p ∈ S <;> simp [hp]
    simp_rw [h]
    rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hs]
  rw [←he,←cylindrical_scalar_integral (hF.indicator hS)]
  have hm := (hF.indicator hS).comp radiusHeight_continuous.measurable
  have hdom (x : E 3) : ‖S.indicator F (radiusHeight x)‖ ≤ F (radiusHeight x) := by
    by_cases hx : radiusHeight x ∈ S <;> simp [hx,Real.norm_eq_abs,abs_of_nonneg,h₀]
  exact integral_mono (hi.mono' hm.aestronglyMeasurable (ae_of_all _ hdom)) hi
    (fun x => (le_abs_self _).trans (hdom x))

theorem invariant_scalar_meridian {q : E 3 → ℝ} (h : ∀ θ x, q (rotate θ x) = q x) (x : E 3) :
    q (meridianLine (radiusHeight x)) = q x := by
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  rw [meridianLine_coords,show (!₂[(radiusHeight x).1,0,(radiusHeight x).2] : E 3) =
    meridianSection (rhoSquared3 x,x 2) from rfl,hθ,h]

theorem invariant_vertical_derivative {q : E 3 → ℝ} (hd : Differentiable ℝ q)
    (h : ∀ θ x, q (rotate θ x) = q x) (θ : ℝ) (x : E 3) :
    spatialPartial 2 q (rotate θ x) = spatialPartial 2 q x := by
  have he : q ∘ rotationMap θ = q := funext (h θ)
  have hh := ((hd _).hasFDerivAt.comp x (rotationMap θ).hasFDerivAt).fderiv
  rw [he] at hh
  change fderiv ℝ q _ (cartesianBasis 2) = fderiv ℝ q x (cartesianBasis 2)
  rw [hh,ContinuousLinearMap.comp_apply,(rotation_basis θ).2.2]
  rfl

/-- At each radius the fundamental theorem of calculus bounds the fourth power
of a slice by a vertical integral. The scale parameter preserves homogeneity. -/
theorem vertical_fourth_trace {d : ℝ × ℝ → ℝ} (hd : ContDiff ℝ ∞ d) {A : ℝ} (hA : 0 < A)
    (s z Z : ℝ) (hz : z ≤ Z) (hZ : d (s,Z) = 0) :
    d (s,z)^4 ≤ ∫ t in Ioc z Z, 2*(d (s,t)^6/A^2+A^2*(meridianD (0,1) d (s,t))^2) := by
  let v := fun t : ℝ => d (s,t)
  let w := fun t : ℝ => meridianD (0,1) d (s,t)
  have hd' : Differentiable ℝ v := (hd.differentiable (by simp)).comp ((differentiable_const _).prodMk differentiable_id)
  have hv := hd'.continuous
  have hw : Continuous w := ((hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.comp (continuous_const.prodMk continuous_id)
  have hder (t : ℝ) : HasDerivAt (fun u => v u^4) (4*v t^3*w t) t := by
    have h := (hd' t).hasDerivAt.pow 4
    have hs := (meridianD_slices (hd.differentiable (by simp) (s,t))).2
    simpa [w,hs,v,Pi.pow_def] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (((continuous_const.mul (hv.pow 3)).mul hw).intervalIntegrable z Z)
  rw [intervalIntegral.integral_of_le hz] at hFTC
  have he : (∫ t in Ioc z Z, -(4*v t^3*w t)) = d (s,z)^4 := by
    rw [integral_neg,hFTC]; simp [v,hZ]
  rw [←he]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
  · exact ((continuous_const.mul (hv.pow 3)).mul hw).neg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (continuous_const.mul (((hv.pow 6).div_const _).add (continuous_const.mul (hw.pow 2)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro t _
    change -(4*v t^3*w t) ≤ 2*(v t^6/A^2+A^2*w t^2)
    field_simp [hA.ne']
    nlinarith only [sq_nonneg (v t^3+A^2*w t)]

set_option maxHeartbeats 1000000 in
/-- For an axially invariant smooth compact scalar the fourth moment on every
radial disk is bounded by its volume sixth moment and its vertical derivative. -/
theorem meridian_disk_fourth_trace (q : Test ℝ) (hrq : ∀ θ x, q (rotate θ x) = q x)
    {A : ℝ} (hA : 0 < A) (r z : ℝ) :
    2*Real.pi*(∫ s in Ioc 0 r, s*q (meridianLine (s,z))^4) ≤
      2*((∫ x, (q x)^6)/A^2+A^2*(∫ x, (spatialPartial 2 q x)^2)) := by
  let d := (q : E 3 → ℝ) ∘ meridianLine
  let w := meridianD (0,1) d
  let F := fun p => 2*(d p^6/A^2+A^2*w p^2)
  let g := fun (p : ℝ × ℝ) => p.1*F p
  have hm : ContDiff ℝ ∞ meridianLine := by unfold meridianLine; fun_prop
  have hd : ContDiff ℝ ∞ d := q.contDiff.comp hm
  have hw : Continuous w := ((hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hF : Continuous F := continuous_const.mul (((hd.continuous.pow 6).div_const _).add (continuous_const.mul (hw.pow 2)))
  have hg : Continuous g := continuous_fst.mul hF
  have hval (x : E 3) : F (radiusHeight x) = 2*(q x^6/A^2+A^2*(spatialPartial 2 q x)^2) := by
    have hv := q.contDiff.differentiable (by simp)
    change 2*(q (meridianLine (radiusHeight x))^6/A^2+
      A^2*(meridianD (0,1) d (radiusHeight x))^2) = _
    rw [invariant_scalar_meridian hrq,(meridianLine_pullback hv _).2,
      invariant_scalar_meridian (invariant_vertical_derivative hv hrq)]
  have h₆ : Integrable (fun x => q x^6) volume := by
    have hc : Continuous (fun x => q x^6) := q.continuous.pow 6
    exact hc.integrable_of_hasCompactSupport (q.hasCompactSupport.comp_left (g := fun v : ℝ => v^6) (by norm_num))
  have h₂ : Integrable (fun x => (spatialPartial 2 q x)^2) := by
    change Integrable (fun x => (partialTest 2 q x)^2) volume
    simpa only [pow_two] using test_product_integrable (partialTest 2 q) (partialTest 2 q)
  have hi : Integrable (fun x => F (radiusHeight x)) := by
    simp_rw [hval]; exact ((h₆.div_const _).add (h₂.const_mul _)).const_mul _
  obtain ⟨R,_,hR⟩ := q.hasCompactSupport.isBounded.exists_pos_norm_le
  let Z := max z (R+1)
  have hz : z ≤ Z := le_max_left ..
  have hzero (s : ℝ) : d (s,Z) = 0 := by
    change q (meridianLine (s,Z)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have h := PiLp.norm_apply_le (meridianLine (s,Z)) (2 : Fin 3)
    have he : meridianLine (s,Z) 2 = Z := by simp [meridianLine,EuclideanSpace.single]
    rw [he,Real.norm_eq_abs] at h
    have := (le_abs_self Z).trans (h.trans (hR _ hs))
    linarith only [this,show R+1 ≤ Z from le_max_right ..]
  let S := Ioc (0:ℝ) r ×ˢ Ioc z Z
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hs : S ⊆ meridianHalf := fun p hp => hp.1.1
  have hloc : IntegrableOn g S := (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod : Integrable g ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc z Z))) := by
    rwa [Measure.prod_restrict,←Measure.volume_eq_prod]
  have hrad : (∫ s in Ioc 0 r, s*d (s,z)^4) ≤ ∫ p in S, g p := by
    rw [Measure.volume_eq_prod,setIntegral_prod g (by rwa [←Measure.volume_eq_prod] : IntegrableOn g S (volume.prod volume))]
    refine setIntegral_mono_on ?_ hprod.integral_prod_left measurableSet_Ioc ?_
    · exact (continuous_id.mul ((hd.continuous.comp (continuous_id.prodMk continuous_const)).pow 4)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · intro s hsr
      change s*d (s,z)^4 ≤ ∫ t in Ioc z Z, s*F (s,t)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (vertical_fourth_trace hd hA s z Z hz (hzero s)) hsr.1.le
  have he := (mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ 2*Real.pi)).trans
    (cylindrical_set_integral_le hF.measurable (fun p => by dsimp [F]; positivity) hi hS hs)
  simp_rw [hval] at he
  rwa [integral_const_mul,integral_add (h₆.div_const _) (h₂.const_mul _),integral_div,integral_const_mul] at he

end Cowling.Weak
