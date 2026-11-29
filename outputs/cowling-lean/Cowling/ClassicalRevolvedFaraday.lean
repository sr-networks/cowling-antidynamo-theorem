module

public import Cowling.ClassicalCavityAngularBalance
public import Cowling.ClassicalLiftedSymmetry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- On a bounded section, the radial Jacobian transfers the square
integrability of a planar profile to its three-dimensional lift. -/
theorem revolved_field_memLp {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hp : D ⊆ positiveMeridian) {F : E 3 → E 3} (hF : Measurable F) {u : E 2 → ℝ}
    (hu : IntegrableOn u D) (hn : ∀ p ∈ D, ∀ θ, ‖F (angleEmbedding θ p)‖^2 = u p) :
    MemLp F 2 (volume.restrict (revolvedDomain D)) := by
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  apply (cylindrical_domain_integrable hD hp (hF.norm.pow_const 2)).mpr
  have hr : Continuous (fun w : E 2 × ℝ => w.1 0) := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.comp continuous_fst
  apply (integrable_cavity_angle_pair hD hb hu hr).congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem hD)] with w hw
  rw [show ‖F (revolvePoint w)‖^2 = u w.1 from hn _ hw _,Real.inner_apply,mul_comm]

theorem revolved_electric_memLp {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hp : D ⊆ positiveMeridian) {e : E 2 → E 2} (hm : Measurable e) (he : MemLp e 2 (volume.restrict D)) :
    MemLp (revolvedElectric e) 2 (volume.restrict (revolvedDomain D)) := by
  apply revolved_field_memLp hD hb hp (revolved_electric_measurable hm)
    ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he)
  intro p h θ
  rw [revolved_electric_at e p θ (hp h),angle_embedding_norm]

theorem revolved_source_memLp {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hp : D ⊆ positiveMeridian) {s : E 2 → ℝ} (hm : Measurable s) (hs : MemLp s 2 (volume.restrict D)) :
    MemLp (revolvedSource s) 2 (volume.restrict (revolvedDomain D)) := by
  apply revolved_field_memLp hD hb hp (revolved_source_measurable hm)
    ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs)
  intro p h θ
  rw [revolved_source_at s p θ (hp h),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (-Real.sin θ*s p)^2+(Real.cos θ*s p)^2+0^2=(s p)^2
  linear_combination (s p)^2*(Real.sin_sq_add_cos_sq θ)

theorem revolved_volume_pairs {D : Set (E 2)} (hD : MeasurableSet D) (hp : D ⊆ positiveMeridian)
    {s : E 2 → ℝ} (hsm : Measurable s) {e : E 2 → E 2} (hem : Measurable e) (v : Test (E 3)) :
    let μ := (volume.restrict D).prod azimuthMeasure
    (∫ x in revolvedDomain D, inner ℝ (revolvedElectric e x) (curl3 v x))+
      (∫ x in revolvedDomain D, inner ℝ (revolvedSource s x) (v x)) =
    (∫ w, inner ℝ (e w.1) (angularCurlTest v w) ∂μ)+(∫ w, s w.1*angularFaradayProbe w.2 v w.1 ∂μ) := by
  have hcurl : Measurable (curl3 v) := by
    have heq : curl3 v = curlTest v := funext (fun x => (curlTest_apply v x).symm)
    rw [heq]; exact (curlTest v).continuous.measurable
  have hE : Measurable (fun x => inner ℝ (revolvedElectric e x) (curl3 v x)) :=
    ((revolved_electric_measurable hem).stronglyMeasurable.inner hcurl.stronglyMeasurable).measurable
  have hB : Measurable (fun x => inner ℝ (revolvedSource s x) (v x)) :=
    ((revolved_source_measurable hsm).stronglyMeasurable.inner v.continuous.stronglyMeasurable).measurable
  rw [cylindrical_domain_integral hD hp hE,cylindrical_domain_integral hD hp hB]
  apply congrArg₂ (·+·)
  · apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem hD)] with w hw
    change w.1 0*inner ℝ (revolvedElectric e (angleEmbedding w.2 w.1)) _ = _
    rw [revolved_electric_at e w.1 w.2 (hp hw)]
    exact (angular_curl_test_pair v w.1 (e w.1) w.2).symm
  · apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem hD)] with w hw
    exact revolved_source_pair s w.1 w.2 (hp hw) v

/-- The volume terms of the physical Faraday identity equal the signed wall
work. The three-dimensional test may vary both along each curve and around
each circle of revolution. -/
theorem revolved_cavity_faraday {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hp : D ⊆ positiveMeridian) {n : ℕ} {γ : Fin n → ℝ → E 2} {s : E 2 → ℝ} (hsm : Measurable s)
    (hs : IntegrableOn s D) {e wall : E 2 → E 2} (hem : Measurable e)
    (he : HasCavityElectricTrace D γ s e wall) (v : Test (E 3)) :
    Integrable (fun θ => ∑ k, ∫ a in Icc (0:ℝ) 1, angularFaradayProbe θ v (γ k a)*cavityLine wall (γ k) a) azimuthMeasure ∧
      (∫ x in revolvedDomain D, inner ℝ (revolvedElectric e x) (curl3 v x))+
      (∫ x in revolvedDomain D, inner ℝ (revolvedSource s x) (v x)) =
      ∫ θ, (∑ k, ∫ a in Icc (0:ℝ) 1, angularFaradayProbe θ v (γ k a)*cavityLine wall (γ k) a) ∂azimuthMeasure := by
  obtain ⟨hi,h⟩ := integrated_cavity_wall_work hD hb hs he v
  exact ⟨hi,(revolved_volume_pairs hD hp hsm hem v).trans h⟩

theorem physical_meridian_lift_coordinates (x : E 3) :
    meridian5 (liftPhysical x) = physicalMeridian x ∧ rhoSquared5 (liftPhysical x) = (physicalMeridian x 0)^2 := by
  have hr : 0 ≤ rhoSquared3 x := by unfold rhoSquared3; positivity
  refine ⟨?_,(slice_radius x).trans (Real.sq_sqrt hr).symm⟩
  ext i
  fin_cases i
  · change Real.sqrt (rhoSquared5 (liftPhysical x)) = Real.sqrt (rhoSquared3 x)
    rw [slice_radius]
  · rfl

theorem physical_meridian_vacuum (d : PhysicalData) (x : E 3)
    (hx : meridionalPoint (physicalMeridian x) ∉ closure d.conductor5) : liftPhysical x ∉ closure d.conductor5 := by
  have hh := (meridian_lift_section (p := physicalMeridian x) (Real.sqrt_nonneg _)).2
  have hr := (physical_meridian_lift_coordinates x).2.trans hh.symm
  obtain ⟨R,hR,hs⟩ := lifted_radius_isometry hr (show liftPhysical x 4 = meridionalPoint (physicalMeridian x) 4 from rfl)
  have hm : MapsTo R d.conductor5 d.conductor5 := by
    intro y hy
    have h : physicalSlice (R y) = physicalSlice y := by
      rw [physicalSlice,physicalSlice,rho5,rho5,(hs y).1,(hs y).2]
    change physicalSlice (R y) ∈ d.conductor
    rwa [h]
  exact fun hc => hx (hR ▸ hm.closure R.continuous hc)

/-- The angular source in the three-dimensional cavity equals the time
derivative of the actual toroidal magnetic field at each physical point. -/
theorem revolved_cavity_magnetic_derivative (d : PhysicalData) (c : CavityFamily)
    (hv : c.VacuumToroidalValues d) {j : Fin c.count} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ (c.amplitude j) t) {x : E 3} (hp : 0 < physicalMeridian x 0)
    (hx : x ∈ revolvedDomain (c.crossSection j)) (hg : meridionalPoint (physicalMeridian x) ∉ closure d.conductor5) :
    HasDerivAt (fun u => d.toroidalField u x)
      (revolvedSource (fun p => deriv (c.amplitude j) t/p 0) x) t := by
  let r := physicalMeridian x 0
  let Q := (!₂[-x 1/r^2,x 0/r^2,0] : E 3)
  obtain ⟨hsec,hr⟩ := physical_meridian_lift_coordinates x
  have hD : meridian5 (liftPhysical x) ∈ c.crossSection j := hsec ▸ hx
  have htgt : deriv (c.amplitude j) t • Q = revolvedSource (fun p => deriv (c.amplitude j) t/p 0) x := by
    ext i
    fin_cases i <;> simp [Q,r,revolvedSource] <;> field_simp [hp.ne']
  rw [←htgt]
  apply (hd.hasDerivAt.smul_const Q).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have hq := (hv u (le_of_lt hu) _ (physical_meridian_vacuum d x hg)).1 j hD
  ext i
  fin_cases i <;> simp [PhysicalData.toroidalField,PhysicalData.toroidalFrom,hq,hr,Q,r] <;> ring

/-- The magnetic time derivative and a constructed square-integrable electric
field obey the physical three-dimensional signed Faraday law on every bounded
off-axis cavity with the stated oriented boundary representation. -/
theorem physical_revolved_cavity_faraday (d : PhysicalData) (c : CavityFamily)
    (hlaw : c.FaradayEquation d) (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t)
    (j : Fin c.count) (hs : Axisymmetric5 (d.wInterior t))
    (ho : IsOpen (c.crossSection j)) (hbd : Bornology.IsBounded (c.crossSection j))
    (hc : IsConnected (c.crossSection j)) (hw : Weak.SmoothBoundary (c.crossSection j))
    (hγ : RepresentsCavityBoundary (c.crossSection j) (c.curve j))
    (hwall : ∀ k u, u ∈ Icc (0:ℝ) 1 → c.curve j k u ∈ frontier (c.crossSection j))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ p ∈ closure (c.crossSection j), δ ≤ p 0)
    (hext : ∀ p ∈ c.crossSection j, meridionalPoint p ∉ closure d.conductor5)
    (hreg : ∀ p ∈ frontier (c.crossSection j),
      ContDiffAt ℝ 2 (d.wInterior t) (meridionalPoint p) ∧ ContDiffAt ℝ 2 (d.qInterior t) (meridionalPoint p) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (meridionalPoint p)) :
    let Ω := revolvedDomain (c.crossSection j)
    ∃ Efield : E 3 → E 3, MemLp Efield 2 (volume.restrict Ω) ∧
      MemLp (fun x => deriv (fun u => d.toroidalField u x) t) 2 (volume.restrict Ω) ∧
      ∀ v : Test (E 3),
        (∫ x in Ω, inner ℝ (Efield x) (curl3 v x)) +
        (∫ x in Ω, inner ℝ (deriv (fun u => d.toroidalField u x) t) (v x)) =
        ∫ θ, (∑ k, ∫ a in Icc (0:ℝ) 1, angularFaradayProbe θ v (c.curve j k a)*
          electricLineIntegrand (fun x => -d.toroidalElectric t x) (c.curve j k) a) ∂azimuthMeasure := by
  let D := c.crossSection j
  let s := fun p : E 2 => deriv (c.amplitude j) t/p 0
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa [D] using hbd.measure_lt_top⟩
  have hp : D ⊆ positiveMeridian := fun p h => hδ.trans_le (hgap p (subset_closure h))
  have hd := (hlaw.2 j t ht).1
  have hsm : Measurable s := measurable_const.div (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.measurable
  have hsb : MemLp s 2 (volume.restrict D) := MemLp.of_bound hsm.aestronglyMeasurable (|deriv (c.amplitude j) t|/δ)
    (ae_restrict_of_forall_mem ho.measurableSet (fun p h => by
      change |deriv (c.amplitude j) t/p 0| ≤ _
      rw [abs_div,abs_of_pos (show 0 < p 0 from hp h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hgap p (subset_closure h))))
  obtain ⟨u,hu⟩ := physical_cavity_electric_trace d c hlaw hv ht j hs ho hbd hc hw hγ hwall hδ hgap hext hreg
  let e := hu.1.toLp u
  have hem : Measurable (fun p => e p) := (Lp.stronglyMeasurable e).measurable
  have he : HasCavityElectricTrace D (c.curve j) s e (d.cavityWallElectric t) := by
    refine ⟨Lp.memLp e,?_⟩
    intro φ
    apply Eq.trans _ ((hu.2 φ).trans (setIntegral_congr_fun ho.measurableSet (fun p h =>
      congrArg (·*φ p) (cavity_azimuthal_time_derivative d c hv ht hd (hp h) h (hext p h)).deriv)))
    apply congrArg (·+_)
    exact integral_congr_ae (hu.1.coeFn_toLp.mono (fun p h => congrArg (fun a => inner ℝ a (cavityRotation (gradient φ p))) h))
  have hΩ : MeasurableSet (revolvedDomain D) := physical_meridian_continuous.measurable ho.measurableSet
  have htime (x) (hx : x ∈ revolvedDomain D) : deriv (fun u => d.toroidalField u x) t = revolvedSource s x :=
    (revolved_cavity_magnetic_derivative d c hv ht hd (hp hx) hx (hext _ hx)).deriv
  refine ⟨revolvedElectric e,revolved_electric_memLp ho.measurableSet hbd hp hem he.1,
    (memLp_congr_ae (ae_restrict_of_forall_mem hΩ htime)).mpr (revolved_source_memLp ho.measurableSet hbd hp hsm hsb),?_⟩
  intro v
  apply Eq.trans _ (revolved_cavity_faraday ho.measurableSet hbd hp hsm (hsb.integrable (by norm_num)) hem he v).2
  exact congrArg (_+·) (setIntegral_congr_fun hΩ (fun x hx => congrArg (fun a => inner ℝ a (v x)) (htime x hx)))

end Cowling
