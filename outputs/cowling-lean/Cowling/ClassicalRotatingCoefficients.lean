module

public import Cowling.ClassicalAngularOscillation
public import Cowling.ClassicalRigidRotation
public import Cowling.ClassicalUniformExtension

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The distributional derivative of a scalar tested strictly inside the
conductor equals its classical derivative there. Local spatial regularity
on the support of the test suffices. -/
theorem conductor_test_partial_pair {G : Set (E 3)} {f : E 3 → ℝ} (p : Test ℝ)
    (ht : tsupport (p : E 3 → ℝ) ⊆ G) (hf : ∀ x ∈ tsupport (p : E 3 → ℝ), ContDiffAt ℝ 1 f x)
    (i : Fin 3) : (∫ x in G, f x*spatialPartial i p x) = -(∫ x in G, gradient f x i*p x) := by
  obtain ⟨u,hu,he⟩ := compact_smooth_side_representative (S := univ) p.hasCompactSupport
    (fun x hx => ⟨f,hf x hx,EventuallyEq.rfl⟩)
  have near (x) (hx : x ∈ tsupport (p : E 3 → ℝ)) : u =ᶠ[𝓝 x] f := by simpa using he x hx
  have l (x : E 3) : f x*spatialPartial i p x = u x*spatialPartial i p x := by
    by_cases hx : x ∈ tsupport (p : E 3 → ℝ)
    · rw [(near x hx).eq_of_nhds]
    · simp [spatialPartial,fderiv_of_notMem_tsupport ℝ hx]
  have r (x : E 3) : gradient f x i*p x = spatialPartial i u x*p x := by
    by_cases hx : x ∈ tsupport (p : E 3 → ℝ)
    · change fderiv ℝ f x _*_ = fderiv ℝ u x _*_
      rw [(near x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have parts := (locally_lipschitz_partial_pair hu.locallyLipschitz i p).2
  simp_rw [l,r]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := G) (f := fun x => u x*spatialPartial i p x)
      (fun x hx => by simp [spatialPartial,fderiv_of_notMem_tsupport ℝ (fun h => hx (ht h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := G) (f := fun x => spatialPartial i u x*p x)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))])]
  exact parts

/-- A pointwise bound for a continuously differentiable coefficient gives
the same bound for the weak spatial gradient on the conductor. -/
theorem classical_spatial_gradient_bound {G : Set (E 3)} (ho : IsOpen G) {f : ℝ × E 3 → ℝ} {L : ℝ}
    (h : ∀ t > (0:ℝ), ∀ x ∈ G, ContDiffAt ℝ 1 (fun y => f (t,y)) x ∧
      ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ L) : SpatialGradientBound G f L := by
  rw [SpatialGradientBound,←restrict_Ioi_eq_restrict_Ici]
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  let F := fun x => f (t,x)
  have gm : Measurable (gradient F) := by
    apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_fderiv_apply_const ℝ F (EuclideanSpace.single i 1)
  refine ⟨gradient F,gm.aestronglyMeasurable,?_,fun p hp i => conductor_test_partial_pair p hp
    (fun x hx => (h t ht x (hp hx)).1) i⟩
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  simpa only [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map] using (h t ht x hx).2

/-- Axisymmetry of the lifted scalar gives the required rotational
invariance of its measurable representative in physical space. -/
theorem measurable_physical_axis_scalar {G : Set (E 3)} {f : ℝ → E 5 → ℝ}
    (hm : AEStronglyMeasurable (fun p : ℝ × E 3 => f p.1 (liftPhysical p.2))
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict G)))
    (hs : ∀ t > (0:ℝ), Axisymmetric5 (f t)) :
    MeasurableAxisScalar G (fun p : ℝ × E 3 => f p.1 (liftPhysical p.2)) := by
  refine ⟨hm,?_⟩
  rw [←restrict_Ioi_eq_restrict_Ici]
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht θ
  filter_upwards with x
  apply hs t ht
  · rw [slice_radius,slice_radius]
    simpa only [rhoSquared3,horizontalMoment,pow_two] using (rotate_moments θ x x).1
  · rfl

/-- Joint measurability is required only on nonnegative times and inside
the physical conductor; all four scalar coefficients use the same measure. -/
def PhysicalData.MeasurableCoefficients (d : PhysicalData) : Prop :=
  ∀ f ∈ [d.eta,d.a,d.vz,d.omega], AEStronglyMeasurable
    (fun p : ℝ × E 3 => f p.1 (liftPhysical p.2))
    ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict d.conductor))

/-- These spatial bounds use the angular shear and hold only inside the
conductor. The meridional velocity enters through its radial quotient and
vertical component. -/
structure PhysicalData.ClassicalEnergyCoefficientBounds (d : PhysicalData) (η₀ η₁ k : ℝ) : Prop where
  nonnegative : 0 ≤ k
  bounds : ∀ t > (0:ℝ), ∀ x ∈ d.conductor5,
    η₀ ≤ d.eta t x ∧ d.eta t x ≤ η₁ ∧ |d.a t x| ≤ k ∧ |d.vz t x| ≤ k
  diffusivity : ∀ t > (0:ℝ), ∀ x ∈ d.conductor5,
    ContDiffAt ℝ 1 (d.eta t) x ∧ ‖gradient (d.eta t) x‖ ≤ k
  shear : ∀ t > (0:ℝ), ∀ x ∈ d.conductor5,
    ContDiffAt ℝ 1 (d.omega t) x ∧ ‖gradient (d.omega t) x‖ ≤ k

/-- Removing a rigid rotation preserves all the scalar symmetries. -/
theorem PhysicalData.rigid_axisymmetry (d : PhysicalData) (α : ℝ → ℝ) (h : d.AxisymmetricData) :
    (d.removeRigidRotation α).AxisymmetricData := by
  intro t ht
  obtain ⟨a,b,c,e,f,g,i,j⟩ := h t ht
  exact ⟨a,b,c,e,f,g,i,fun x y hr hz => congrArg (·-α t) (j x y hr hz)⟩

/-- The uniform spatial coefficient bounds are invariant under rigid
rotation because their angular component is the spatial gradient. -/
theorem PhysicalData.rigid_spatial_bounds (d : PhysicalData) (α : ℝ → ℝ) {η₀ η₁ k : ℝ}
    (h : UniformSpatialBounds d η₀ η₁ k) : UniformSpatialBounds (d.removeRigidRotation α) η₀ η₁ k := by
  refine ⟨h.eta0_pos,h.bound_nonneg,h.ellipticity,h.eta_c2,h.a_c2,h.velocity_c2,h.eta_axis_quotient,?_⟩
  intro t ht x hx
  simpa only [PhysicalData.removeRigidRotation,gradient,spatialPartial,fderiv_sub_const] using h.omega_gradient t ht x hx

/-- The stronger spatial coefficient bounds supply the lower-order bounds
needed for energy decay. The angular hypothesis concerns only its shear. -/
theorem UniformSpatialBounds.classical_energy_bounds {d : PhysicalData} {η₀ η₁ k : ℝ}
    (h : UniformSpatialBounds d η₀ η₁ k)
    (hΩ : ∀ t > (0:ℝ), ∀ x ∈ d.conductor5, ContDiffAt ℝ 1 (d.omega t) x) :
    d.ClassicalEnergyCoefficientBounds η₀ η₁ (5*k) := by
  have hk := h.bound_nonneg
  have hle : k ≤ 5*k := by linarith
  refine ⟨by positivity,?_,?_,?_⟩
  · intro t ht x hx
    obtain ⟨a,b⟩ := h.ellipticity t ht.le x (subset_closure hx)
    exact ⟨a,b,((h.a_c2 t ht.le).2 x (subset_closure hx)).1.trans hle,
      ((h.velocity_c2 t ht.le 4).2 x (subset_closure hx)).1.trans hle⟩
  · intro t ht x hx
    refine ⟨((h.eta_c2 t ht.le).1.of_le (by decide)).contDiffAt,?_⟩
    exact lifted_norm_of_coordinate_bound hk ((h.eta_c2 t ht.le).2 x (subset_closure hx)).2.1
  · intro t ht x hx
    exact ⟨hΩ t ht x hx,(h.omega_gradient t ht.le x (subset_closure hx)).trans hle⟩

/-- Every classical coefficient family with bounded shear admits a
measurable time-dependent rigid rotation for which the coefficients are
admissible in the global weak Faraday theorem. -/
theorem PhysicalData.admissible_in_rotating_frame (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) {η₀ η₁ k : ℝ} (hc : d.ClassicalEnergyCoefficientBounds η₀ η₁ k)
    (hm : d.MeasurableCoefficients) :
    ∃ (α : ℝ → ℝ) (L : ℝ), 0 ≤ L ∧ Admissible d.conductor (d.removeRigidRotation α).weakCoefficients η₀ η₁ L := by
  have : NeZero (volume.restrict d.conductor) := ⟨fun h => (geo.isOpen.measure_pos volume geo.connected.nonempty).ne'
    (Measure.restrict_eq_zero.mp h)⟩
  have hω := hm (d.omega) (by simp)
  obtain ⟨x₀,hx₀,hα⟩ := ((ae_restrict_mem geo.isOpen.measurableSet).and hω.prodMk_right).exists
  let α (t : ℝ) := d.omega t (liftPhysical x₀)
  let C := d.removeRigidRotation α
  have mα : AEStronglyMeasurable (fun p : ℝ × E 3 => α p.1) ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict d.conductor)) :=
    hα.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  obtain ⟨D,hD,H⟩ := d.angular_oscillation geo hx₀
  let L := max k (max (k*‖physicalLiftLinear‖) (D*k))
  have hl : k ≤ L := le_max_left ..
  have hl' : k*‖physicalLiftLinear‖ ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hl'' : D*k ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hk := hc.nonnegative
  have symm := d.rigid_axisymmetry α hs
  refine ⟨α,L,hk.trans hl,measurable_physical_axis_scalar (hm _ (by simp)) (fun t ht => (hs t ht.le).2.2.2.2.1),
    measurable_physical_axis_scalar (hm _ (by simp)) (fun t ht => (hs t ht.le).2.2.2.2.2.1),
    measurable_physical_axis_scalar (hm _ (by simp)) (fun t ht => (hs t ht.le).2.2.2.2.2.2.1),
    measurable_physical_axis_scalar (f := C.omega) (hω.sub mα) (fun t ht => (symm t ht.le).2.2.2.2.2.2.2),?_,?_,?_⟩
  · apply classical_spatial_gradient_bound geo.isOpen
    intro t ht x hx
    obtain ⟨hs,hb⟩ := hc.diffusivity t ht _ ((d.mem_lift_conductor geo x).mpr hx)
    exact ⟨physical_slice_contDiffAt hs,(physical_scalar_derivative_bound (hs.differentiableAt (by decide))).trans
      ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans hl')⟩
  · apply classical_spatial_gradient_bound geo.isOpen
    intro t ht x hx
    obtain ⟨hs,hb⟩ := hc.shear t ht _ ((d.mem_lift_conductor geo x).mpr hx)
    refine ⟨(physical_slice_contDiffAt hs).sub (contDiffAt_const (c := α t)),?_⟩
    change ‖fderiv ℝ (fun y => d.omega t (liftPhysical y)-α t) x‖ ≤ L
    rw [fderiv_sub_const]
    exact (physical_scalar_derivative_bound (hs.differentiableAt (by decide))).trans
      ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans hl')
  · rw [←restrict_Ioi_eq_restrict_Ici]
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    filter_upwards [ae_restrict_mem geo.isOpen.measurableSet] with x hx
    obtain ⟨a,b,c,e⟩ := hc.bounds t ht _ ((d.mem_lift_conductor geo x).mpr hx)
    exact ⟨a,b,c.trans hl,e.trans hl,(H hk (fun y hy =>
      ⟨(hc.shear t ht y hy).1.differentiableAt (by decide),(hc.shear t ht y hy).2⟩) x hx).trans hl''⟩

end Cowling
