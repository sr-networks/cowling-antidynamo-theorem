module

public import Cowling.ClassicalRevolvedDomain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The radial and vertical components of the physical test curl include the
Jacobian of the cylindrical change of variables. -/
def angularCurlTest (v : Test (E 3)) (w : E 2 × ℝ) : E 2 :=
  let b := curl3 v (revolvePoint w)
  w.1 0 • (!₂[radialComponent w.2 b,b 2] : E 2)

theorem angular_curl_test_pair (v : Test (E 3)) (p e : E 2) (θ : ℝ) :
    inner ℝ e (angularCurlTest v (p,θ)) = p 0*inner ℝ (angleEmbedding θ e) (curl3 v (angleEmbedding θ p)) := by
  let b := curl3 v (angleEmbedding θ p)
  rw [angle_embedding_apply θ e,inner_eq_dot,inner_eq_dot,dot,dot,Fin.sum_univ_two,Fin.sum_univ_three]
  change e 0*(p 0*(Real.cos θ*b 0+Real.sin θ*b 1))+e 1*(p 0*b 2) =
    p 0*(e 0*Real.cos θ*b 0+e 0*Real.sin θ*b 1+e 1*b 2)
  ring

theorem angular_curl_test_continuous (v : Test (E 3)) : Continuous (angularCurlTest v) := by
  have hb : Continuous (fun w => curl3 v (revolvePoint w)) := by
    simp_rw [←curlTest_apply]
    exact (curlTest v).continuous.comp revolve_point_continuous
  have h (i : Fin 3) : Continuous (fun w => curl3 v (revolvePoint w) i) :=
    (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp hb
  unfold angularCurlTest
  apply Continuous.smul ((EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.comp continuous_fst)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((Real.continuous_cos.comp continuous_snd).mul (h 0)).add ((Real.continuous_sin.comp continuous_snd).mul (h 1))
  · exact h 2

theorem angular_faraday_probe_continuous (v : Test (E 3)) :
    Continuous (fun w : E 2 × ℝ => angularFaradayProbe w.2 v w.1) := by
  have h (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp (v.continuous.comp revolve_point_continuous)
  exact ((EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
    (((Real.continuous_sin.comp continuous_snd).neg.mul (h 0)).add ((Real.continuous_cos.comp continuous_snd).mul (h 1)))

theorem angular_faraday_gradient_continuous (v : Test (E 3)) :
    Continuous (fun w : E 2 × ℝ => gradient (angularFaradayProbe w.2 v) w.1) := by
  let A := fun (i j : Fin 3) (w : E 2 × ℝ) => spatialPartial i (fun y => v y j) (revolvePoint w)
  have ha (i j) : Continuous (A i j) := (partialTest i (coordTest v j)).continuous.comp revolve_point_continuous
  let U := fun (i : Fin 3) (w : E 2 × ℝ) => v (revolvePoint w) i
  have hu (i) : Continuous (U i) := (coordTest v i).continuous.comp revolve_point_continuous
  let s := fun w : E 2 × ℝ => Real.sin w.2
  let c := fun w : E 2 × ℝ => Real.cos w.2
  have hs : Continuous s := Real.continuous_sin.comp continuous_snd
  have hc : Continuous c := Real.continuous_cos.comp continuous_snd
  have hr : Continuous (fun w : E 2 × ℝ => w.1 0) := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.comp continuous_fst
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun w : E 2 × ℝ => spatialPartial 0 (angularFaradayProbe w.2 v) w.1)
    simp_rw [(cylindrical_probe_partials _ v _).1]
    exact ((hs.neg.mul (hu 0)).add (hc.mul (hu 1))).add
      (hr.mul ((hs.neg.mul ((hc.mul (ha 0 0)).add (hs.mul (ha 1 0)))).add
        (hc.mul ((hc.mul (ha 0 1)).add (hs.mul (ha 1 1))))))
  · change Continuous (fun w : E 2 × ℝ => spatialPartial 1 (angularFaradayProbe w.2 v) w.1)
    simp_rw [(cylindrical_probe_partials _ v _).2]
    exact hr.mul ((hs.neg.mul (ha 2 0)).add (hc.mul (ha 2 1)))

theorem full_angle_integral_zero {f g : ℝ → ℝ} (h : ∀ θ, HasDerivAt f (g θ) θ)
    (hc : Continuous g) (hend : f Real.pi = f (-Real.pi)) : (∫ θ, g θ ∂azimuthMeasure) = 0 := by
  have h₀ : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
    (f := f) (f' := g) (fun θ _ => h θ) (hc.intervalIntegrable ..)
  rwa [intervalIntegral.integral_of_le h₀,integral_Ioc_eq_integral_Ioo,hend,sub_self] at he

def angularCurlDiscrepancy (v : Test (E 3)) (p e : E 2) (θ : ℝ) : ℝ :=
  inner ℝ e (angularCurlTest v (p,θ)) + inner ℝ e (cavityRotation (gradient (angularFaradayProbe θ v) p))

theorem angular_discrepancy_derivative (v : Test (E 3)) (p e : E 2) (θ : ℝ) :
    HasDerivAt (angularWallPrimitive v p e) (angularCurlDiscrepancy v p e θ) θ := by
  unfold angularCurlDiscrepancy
  rw [angular_curl_test_pair v p e θ]
  exact angular_wall_derivative v p e θ

theorem angular_discrepancy_continuous (v : Test (E 3)) (p e : E 2) :
    Continuous (angularCurlDiscrepancy v p e) := by
  have hcp : Continuous (fun θ : ℝ => (p,θ)) := continuous_const.prodMk continuous_id
  have h₁ : Continuous (fun θ => angularCurlTest v (p,θ)) := (angular_curl_test_continuous v).comp hcp
  let P : E 2 × ℝ → E 2 := fun w => gradient (angularFaradayProbe w.2 v) w.1
  have hP : Continuous P := angular_faraday_gradient_continuous v
  have h₂ := (cavityRotation.continuous.comp hP).comp hcp
  have h₃ := (continuous_const (y := e)).inner (𝕜 := ℝ) h₂
  exact ((continuous_const (y := e)).inner (𝕜 := ℝ) h₁).add h₃

theorem angular_primitive_endpoints (v : Test (E 3)) (p e : E 2) :
    angularWallPrimitive v p e Real.pi = angularWallPrimitive v p e (-Real.pi) := by
  simp only [angularWallPrimitive,radialComponent,angle_embedding_apply,Real.cos_neg,Real.sin_neg,Real.sin_pi,neg_zero]

theorem angular_curl_cancellation (v : Test (E 3)) (p e : E 2) :
    (∫ θ, angularCurlDiscrepancy v p e θ ∂azimuthMeasure) = 0 :=
  full_angle_integral_zero (angular_discrepancy_derivative v p e) (angular_discrepancy_continuous v p e)
    (angular_primitive_endpoints v p e)

/-- Pairing an integrable planar field with a continuous family of tests is
integrable in both angle and position on a bounded section. -/
theorem integrable_cavity_angle_pair {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {u : E 2 → Y} (hu : IntegrableOn u D) {f : E 2 × ℝ → Y} (hf : Continuous f) :
    Integrable (fun w : E 2 × ℝ => inner ℝ (u w.1) (f w)) ((volume.restrict D).prod azimuthMeasure) := by
  obtain ⟨K,hK⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn hf.continuousOn
  apply ((hu.norm.comp_fst azimuthMeasure).mul_const K).mono'
    ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner hf.aestronglyMeasurable)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem hD),
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict D)).ae (ae_restrict_mem (measurableSet_Ioo (a := -Real.pi) (b := Real.pi)))] with w hw hθ
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hK w ⟨subset_closure hw,hθ.1.le,hθ.2.le⟩) (norm_nonneg _))

/-- Integrating the angular slices converts the planar curl to the Cartesian
curl tested by an arbitrary physical vector field. -/
theorem integrated_angular_faraday {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {s : E 2 → ℝ} (hs : IntegrableOn s D) {e : E 2 → E 2} (hi : IntegrableOn e D)
    (v : Test (E 3)) {work : ℝ → ℝ}
    (hprobe : ∀ θ, (∫ p in D, inner ℝ (e p) (cavityRotation (gradient (angularFaradayProbe θ v) p)))+
      work θ = ∫ p in D, s p*angularFaradayProbe θ v p) :
    let μ := (volume.restrict D).prod azimuthMeasure
    Integrable work azimuthMeasure ∧
      (∫ w, inner ℝ (e w.1) (angularCurlTest v w) ∂μ) +
      (∫ w, s w.1*angularFaradayProbe w.2 v w.1 ∂μ) = ∫ θ, work θ ∂azimuthMeasure := by
  let μ := (volume.restrict D).prod azimuthMeasure
  let A := fun w : E 2 × ℝ => inner ℝ (e w.1) (angularCurlTest v w)
  let B := fun w : E 2 × ℝ => inner ℝ (e w.1) (cavityRotation (gradient (angularFaradayProbe w.2 v) w.1))
  let S := fun w : E 2 × ℝ => s w.1*angularFaradayProbe w.2 v w.1
  have hA : Integrable A μ := integrable_cavity_angle_pair hD hb hi (angular_curl_test_continuous v)
  have hB : Integrable B μ := integrable_cavity_angle_pair hD hb hi (cavityRotation.continuous.comp (angular_faraday_gradient_continuous v))
  have hS : Integrable S μ := by
    simpa only [Real.inner_apply] using integrable_cavity_angle_pair hD hb hs (angular_faraday_probe_continuous v)
  have hz : (∫ w, A w ∂μ)+(∫ w, B w ∂μ) = 0 := by
    rw [←integral_add hA hB]
    change (∫ w, (A+B) w ∂(volume.restrict D).prod azimuthMeasure) = 0
    rw [integral_prod _ (hA.add hB)]
    exact integral_eq_zero_of_ae (ae_of_all _ (fun p => angular_curl_cancellation v p (e p)))
  have hsum (θ : ℝ) : work θ =
      (∫ p in D, S (p,θ))-(∫ p in D, B (p,θ)) := by
    have h := hprobe θ
    change (∫ p in D, B (p,θ))+_ = ∫ p in D, S (p,θ) at h
    linarith
  have hwork := funext hsum
  constructor
  · rw [hwork]
    exact hS.integral_prod_right.sub hB.integral_prod_right
  change (∫ w, A w ∂μ)+(∫ w, S w ∂μ) = ∫ θ, work θ ∂azimuthMeasure
  rw [hwork]
  rw [integral_sub hS.integral_prod_right hB.integral_prod_right,←integral_prod_symm _ hS,←integral_prod_symm _ hB]
  linarith

/-- Integrating the planar Green identity over a full turn gives the signed
angular wall work for every smooth three-dimensional vector test. -/
theorem integrated_cavity_wall_work {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {n : ℕ} {γ : Fin n → ℝ → E 2} {s : E 2 → ℝ} (hs : IntegrableOn s D)
    {e wall : E 2 → E 2} (he : HasCavityElectricTrace D γ s e wall) (v : Test (E 3)) :
    let μ := (volume.restrict D).prod azimuthMeasure
    Integrable (fun θ => ∑ k, ∫ a in Icc (0:ℝ) 1, angularFaradayProbe θ v (γ k a)*cavityLine wall (γ k) a) azimuthMeasure ∧
    (∫ w, inner ℝ (e w.1) (angularCurlTest v w) ∂μ) +
      (∫ w, s w.1*angularFaradayProbe w.2 v w.1 ∂μ) =
      ∫ θ, (∑ k, ∫ a in Icc (0:ℝ) 1, angularFaradayProbe θ v (γ k a)*cavityLine wall (γ k) a) ∂azimuthMeasure := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top⟩
  exact integrated_angular_faraday hD hb hs (he.1.integrable (by norm_num)) v (fun θ => he.2 (angularFaradayProbe θ v))

end Cowling
