module

public import Cowling.WeakStreamPrimitive
public import Cowling.WeakRotation

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal

namespace Cowling.Weak

/-- The squared norm of a continuous equivariant field on the meridian is
integrable with cylindrical volume whenever the physical field has finite energy. -/
theorem smooth_meridian_field_energy {f : E 3 → E 3} (hf : Continuous f) (hE : MemLp f 2 volume)
    (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x)) :
    IntegrableOn (fun p : ℝ × ℝ => p.1*‖f (meridianLine p)‖^2) meridianHalf := by
  let e := fun p => ‖f (meridianLine p)‖^2
  have hm : Continuous meridianLine := by unfold meridianLine; fun_prop
  have he : Continuous e := (hf.comp hm).norm.pow 2
  have hval (x : E 3) : e (radiusHeight x) = ‖f x‖^2 := by
    obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
    change ‖f (meridianLine (radiusHeight x))‖^2 = _
    rw [meridianLine_coords,show (!₂[(radiusHeight x).1,0,(radiusHeight x).2] : E 3) =
      meridianSection (rhoSquared3 x,x 2) from rfl,hθ,hrot,rotate_norm]
  have hsrc := (memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).mp hE
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg ‖f x‖))).mp hsrc.hasFiniteIntegral
  have h := cylindrical_lintegral (fun p => ENNReal.ofReal (e p)) (ENNReal.measurable_ofReal.comp he.measurable)
  simp only [hval] at h
  rw [h] at hfin
  have h₀ : ENNReal.ofReal (2*Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hb : (∫⁻ p in meridianHalf, ENNReal.ofReal p.1*ENNReal.ofReal (e p)) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hfin with h | h | h
    · exact h.2
    · exact (h₀ h).elim
    · simp [h]
  refine ⟨(continuous_fst.mul he).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem isOpen_meridianHalf.measurableSet
    (fun p hp => mul_nonneg (show 0 ≤ p.1 from le_of_lt hp) (sq_nonneg _)))]
  apply lt_of_eq_of_lt _ hb
  apply setLIntegral_congr_fun isOpen_meridianHalf.measurableSet
  intro p hp
  exact ENNReal.ofReal_mul (le_of_lt hp)

/-- The radial flux primitive represents the energy potential and its curl
equals the entire meridional part of a smooth physical field. -/
theorem smooth_stream_recovery {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f)
    (hE : MemLp f 2 volume) (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x))
    (hdiv : ∀ x, divergence f x = 0) :
    ∃ v : poloidalEnergySpace, RepresentsPoloidalJet
      (streamPotential (fun p => f (meridianLine p) 2)) v.val ∧
      cylindricalCurl v = meridionalProjection (hE.toLp f) := by
  let b := fun p => f (meridianLine p) 0
  let d := fun p => f (meridianLine p) 2
  have hm : ContDiff ℝ ∞ meridianLine := by unfold meridianLine; fun_prop
  have hs (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp (hf.comp hm)
  have hd : ContDiff ℝ ∞ d := hs 2
  have hb : ContDiff ℝ ∞ b := hs 0
  have hcompat := meridian_divergence_of_rotation (hf.differentiable (by simp)) hrot hdiv
  have hki : IntegrableOn (fun p : ℝ × ℝ => p.1*((d p)^2+(b p)^2)) meridianHalf := by
    apply (smooth_meridian_field_energy hf.continuous hE hrot).mono'
      (continuous_fst.mul ((hd.continuous.pow 2).add (hb.continuous.pow 2))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with p hp
    have hr : 0 ≤ p.1 := le_of_lt hp
    change ‖p.1*(d p^2+b p^2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr (add_nonneg (sq_nonneg _) (sq_nonneg _))),norm3_sq]
    apply mul_le_mul_of_nonneg_left _ hr
    dsimp [b,d]; linarith only [sq_nonneg (f (meridianLine p) 1)]
  obtain ⟨v,hv⟩ := finite_energy_stream_jet hb hd hcompat hki
  refine ⟨v,hv,?_⟩
  let j := v.val
  let m := meridionalCurl j
  have hr (i : Fin 3) := radiusHeight_quasi.ae (hv i)
  have hm₀ : (m 0 : MeridianL2) =ᵐ[volume.restrict meridianHalf] fun p => -j 1 p := Lp.coeFn_neg _
  have hm₁ : (m 1 : MeridianL2) =ᵐ[volume.restrict meridianHalf] fun p => j 0 p+j 2 p := Lp.coeFn_add _ _
  apply Lp.ext
  filter_upwards [meridianLiftField_ae m,meridionalProjection_ae (hE.toLp f),hE.coeFn_toLp,
    radiusHeight_quasi.ae hm₀,radiusHeight_quasi.ae hm₁,hr 0,hr 1,hr 2,
    radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hL hQ hB h₀ h₁ h₂ h₃ h₄ hx
  let p := radiusHeight x
  have hp : 0 < p.1 := hx
  have hy : meridianLine p = meridianSection (rhoSquared3 x,x 2) := meridianLine_coords p
  have he := equivariant_meridian_components hrot x hp
  change meridianLiftField m x = meridionalProjection (hE.toLp f) x
  rw [hL,hQ,hB,he,←hy]
  change m 0 p = -j 1 p at h₀
  change m 1 p = j 0 p+j 2 p at h₁
  change j 0 p = Real.sqrt p.1*meridianD (1,0) (streamPotential d) p at h₂
  change j 1 p = Real.sqrt p.1*meridianD (0,1) (streamPotential d) p at h₃
  change j 2 p = streamPotential d p/Real.sqrt p.1 at h₄
  obtain ⟨hbr,hbz⟩ := streamPotential_recovers hb hd hcompat p hp
  change !₂[x 0/p.1*m 0 p/Real.sqrt p.1,x 1/p.1*m 0 p/Real.sqrt p.1,m 1 p/Real.sqrt p.1] =
    !₂[x 0/p.1*b p,x 1/p.1*b p,d p]
  rw [h₀,h₁,h₂,h₃,h₄,←hbr,←hbz]
  ext i
  fin_cases i <;> simp <;> field_simp [hp.ne',Real.sqrt_ne_zero'.mpr hp]
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

/-- For a smooth axisymmetric solenoidal physical field the recovered curl equals
its entire radial and vertical part in L² on all of space. -/
theorem smooth_recovered_curl_eq_meridional {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f)
    (hE : MemLp f 2 volume) (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x))
    (hdiv : ∀ x, divergence f x = 0) {u : poloidalEnergySpace}
    (hrec : ∀ v, inner ℝ (cylindricalCurl u) (cylindricalCurl v) = inner ℝ (hE.toLp f) (cylindricalCurl v)) :
    cylindricalCurl u = meridionalProjection (hE.toLp f) := by
  obtain ⟨v,_,hv⟩ := smooth_stream_recovery hf hE hrot hdiv
  exact (recovered_curl_eq_meridional_iff hrec).mpr (subset_closure ⟨v,hv⟩)

end Cowling.Weak
