module

public import Cowling.ClassicalPhysicalTheorem

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Continuity extends equality on a local open side to equality on its
closure near the same point. -/
theorem local_side_equality_closure {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [T2Space F]
    {S : Set X} {x : X} {u b : X → F} (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y) (hb : Continuous b)
    (h : ∀ᶠ y in 𝓝 x, y ∈ S → u y = b y) : ∀ᶠ y in 𝓝 x, y ∈ closure S → u y = b y := by
  filter_upwards [hu,eventually_eventually_nhds.mpr h] with y hc hy hcl
  let : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have eq : u =ᶠ[𝓝[S] y] b := eventually_nhdsWithin_iff.mpr hy
  exact tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' eq)
    (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Continuous magnetic matching and local smooth extensions from the two
open sides give matching one-sided representatives on the closed sides. -/
theorem matched_field_from_open_sides {G : Set (E 3)} (geo : Geometry G) {b : E 3 → E 3} (hb : Continuous b)
    (interior : ∀ x ∈ closure G, ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∈ G → u y = b y)
    (exterior : ∀ x ∉ G, ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∉ closure G → u y = b y) :
    MatchedC1 G b := by
  intro x
  have get (S : Set (E 3)) (H : x ∈ closure S → ∃ u : E 3 → E 3,
      ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → u y = b y) :
      ∃ u : E 3 → E 3, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 u y ∧ (y ∈ closure S → u y = b y) := by
    by_cases hx : x ∈ closure S
    · obtain ⟨u,hu,h⟩ := H hx
      have hr := hu.eventually (by decide)
      exact ⟨u,hr.and (local_side_equality_closure (hr.mono (fun _ h => h.continuousAt)) hb h)⟩
    · refine ⟨fun _ => 0,mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx) (fun y hy => ⟨contDiffAt_const,fun h => (hy h).elim⟩)⟩
  obtain ⟨u,hu⟩ := get G (interior x)
  obtain ⟨v,hv⟩ := get (closure G)ᶜ (fun hx => exterior x (show x ∈ Gᶜ by rwa [geometry_vacuum_closure geo] at hx))
  rw [geometry_vacuum_closure geo] at hv
  obtain ⟨U,h,op,hx⟩ := _root_.eventually_nhds_iff.mp (hu.and hv)
  exact ⟨U,op,hx,u,v,fun y hy => (h y hy).1.1.contDiffWithinAt,fun y hy => (h y hy).2.1.contDiffWithinAt,
    fun y hy => ((h y hy.1).1.2 hy.2).symm,fun y hy => ((h y hy.1).2.2 hy.2).symm⟩

/-- The infinitesimal generator of rotations is a smooth Cartesian vector field. -/
theorem rotation_generator_smooth : ContDiff ℝ ∞ rotationGenerator := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.neg
  · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff
  · exact contDiff_const

/-- The matched scalar traces make the reconstructed three-dimensional
magnetic field continuous, including the rotation axis. -/
theorem PhysicalData.matched_field_continuous (d : PhysicalData) (htr : d.TransmissionRegularity)
    {t : ℝ} (ht : 0 ≤ t) : Continuous (d.magneticField t) := by
  have hL := physicalLiftLinear.continuous.congr physicalLiftLinear_apply
  apply (continuous_poloidal_reconstruction (htr t ht).1).add
  change Continuous (PhysicalData.toroidalFrom (d.q t))
  simp only [funext (toroidal_reconstruction_generator (d.q t))]
  exact ((htr t ht).2.comp hL).smul rotation_generator_smooth.continuous

/-- The vacuum value and derivatives of the poloidal potential supply a
smooth magnetic representative on the vacuum side at every physical wall. -/
theorem PhysicalData.vacuum_poloidal_representative_of_parabolic_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (hr : d.PoloidalParabolicRegularity t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∉ closure d.conductor → u y = d.poloidalField t y := by
  have space : ContDiff ℝ 2 (fun y : E 5 => (t,y)) := contDiff_const.prodMk contDiff_id
  by_cases hc : liftPhysical x ∈ closure d.conductor5
  · have wall : liftPhysical x ∈ frontier d.conductor5 := by
      rw [(d.lifted_conductor_open_bounded geo).1.frontier_eq]
      exact ⟨hc,fun h => hx ((d.mem_lift_conductor geo x).mp h)⟩
    obtain ⟨W,hW,he⟩ := hr.exterior ⟨_,wall⟩
    let w (z : E 5) := W (t,z)
    have wh : ContDiffAt ℝ 2 w (liftPhysical x) := hW.spatial
    refine ⟨PhysicalData.poloidalFrom w,local_poloidal_reconstruction wh,?_⟩
    have H := d.poloidal_vacuum_first_jets htr hr.positive hW.joint he
    have lift := physicalLiftLinear.continuous.congr physicalLiftLinear_apply
    filter_upwards [((space.continuous.comp lift).tendsto x).eventually H] with y hy hyD
    obtain ⟨eq,jet⟩ := hy (subset_closure (physical_meridian_vacuum d y (meridional_point_in_vacuum d geo hyD)))
    change w (liftPhysical y) = d.w t (liftPhysical y) at eq
    change fderiv ℝ w (liftPhysical y) = fderiv ℝ (d.w t) (liftPhysical y) at jet
    simp only [PhysicalData.poloidalField,PhysicalData.poloidalFrom,spatialPartial,eq,jet]
  · have h := hr.vacuum _ hc
    exact ⟨d.poloidalField t,local_poloidal_reconstruction h.spatial,Eventually.of_forall (fun _ _ => rfl)⟩

theorem PhysicalData.vacuum_poloidal_representative_of_energy_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (hr : d.PoloidalEnergyRegularity t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∉ closure d.conductor → u y = d.poloidalField t y :=
  d.vacuum_poloidal_representative_of_parabolic_regularity geo htr hr.parabolic hx

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalData.vacuum_poloidal_representative (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (hr : d.CurrentSliceRegularity t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∉ closure d.conductor → u y = d.poloidalField t y :=
  d.vacuum_poloidal_representative_of_energy_regularity geo htr hr.energy hx

/-- Each open vacuum component has one smooth toroidal representative near
its closure. On an off-axis component its denominator stays positive. -/
theorem PhysicalCavitySections.vacuum_toroidal_representative {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    {t : ℝ} (ht : 0 ≤ t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∉ closure d.conductor → u y = d.toroidalField t y := by
  have hxD : x ∈ closure (closure d.conductor)ᶜ := by rw [geometry_vacuum_closure geo]; exact hx
  obtain ⟨U,hU,hxU,V,hV,H⟩ := single_vacuum_component_near geo.isOpen geo.physicalBoundary hxD
  have vmem {y} (h : y ∈ U) (hv : y ∉ closure d.conductor) : y ∈ V := H y h hv ▸ mem_connectedComponentIn hv
  have hxV : x ∈ closure V := by
    apply mem_closure_iff_nhds.mpr
    intro A hA
    obtain ⟨y,⟨hyA,hyU⟩,hy⟩ := mem_closure_iff_nhds.mp hxD _ (inter_mem hA (hU.mem_nhds hxU))
    exact ⟨y,hyA,vmem hyU hy⟩
  have rev (j : Fin c.count) : revolvedDomain (c.crossSection j) = (P.component j).val := by
    rw [P.section_eq]
    have h := (mem_toroidalCavities geo).mp (P.component j).property
    exact revolved_active_section geo h.1 h.2
  by_cases active : ∃ j, (P.component j).val = V
  · obtain ⟨j,hj⟩ := active
    have hc := ((mem_toroidalCavities geo).mp (P.component j).property).2
    rw [hj] at hc
    obtain hax|⟨r,hr,gap⟩ := geo.axisOrGap V hV hc.1
    · exact (hax.elim (fun y h => hc.2 y h.1 h.2)).elim
    let u (p : E 3) := (c.amplitude j t/rhoSquared3 p) • rotationGenerator p
    have rc : ContDiff ℝ 1 rhoSquared3 := by unfold rhoSquared3; fun_prop
    have vc : ContDiff ℝ 1 rotationGenerator := rotation_generator_smooth.of_le (by simp)
    refine ⟨u,(contDiffAt_const.div rc.contDiffAt (hr.trans_le (gap x hxV)).ne').smul vc.contDiffAt,?_⟩
    filter_upwards [hU.mem_nhds hxU] with y hy hyD
    have hyV := vmem hy hyD
    have hrj : y ∈ revolvedDomain (c.crossSection j) := by rwa [rev,hj]
    have hq := (vac t ht (liftPhysical y) (physical_meridian_vacuum d y (meridional_point_in_vacuum d geo hyD))).1 j
      ((physical_meridian_lift_coordinates y).1.symm ▸ hrj)
    simp only [u,PhysicalData.toroidalField,toroidal_reconstruction_generator,hq,slice_radius]
  · refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards [hU.mem_nhds hxU] with y hy hyD
    have hq := (vac t ht (liftPhysical y) (physical_meridian_vacuum d y (meridional_point_in_vacuum d geo hyD))).2
    have no (j) (he : meridian5 (liftPhysical y) ∈ c.crossSection j) : False := by
      have hrev : y ∈ revolvedDomain (c.crossSection j) := by
        change physicalMeridian y ∈ c.crossSection j
        rwa [(physical_meridian_lift_coordinates y).1] at he
      rw [rev] at hrev
      have hc := ((mem_toroidalCavities geo).mp (P.component j).property).1
      exact active ⟨j,(vacuum_component_of_point hc hrev).symm.trans (H y hy hyD)⟩
    simp [PhysicalData.toroidalField,toroidal_reconstruction_generator,hq no]

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.vacuum_toroidal_representative {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    {t : ℝ} (ht : 0 ≤ t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : E 3 → E 3, ContDiffAt ℝ 1 u x ∧ ∀ᶠ y in 𝓝 x, y ∉ closure d.conductor → u y = d.toroidalField t y :=
  P.sections.vacuum_toroidal_representative (d := d) vac ht hx

/-- Scalar transmission and the actual vacuum cavity values give the
matching one-sided magnetic fields needed by global Faraday testing. -/
theorem PhysicalCavitySections.matched_magnetic_field_of_parabolic_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    {t : ℝ} (hr : d.PoloidalParabolicRegularity t) (reg : d.ToroidalPowerRegularity) :
    MatchedC1 d.conductor (d.magneticField t) := by
  apply matched_field_from_open_sides geo (d.matched_field_continuous htr hr.positive.le)
  · intro x hx
    have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun y hy =>
      (d.mem_lift_conductor geo y).mpr hy).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
    have pol := local_poloidal_reconstruction (hr.spatial _ (lift hx))
    have tor : ContDiffAt ℝ 1 (PhysicalData.toroidalFrom (d.qInterior t)) x := by
      rw [funext (toroidal_reconstruction_generator (d.qInterior t))]
      exact (physical_slice_contDiffAt ((reg.spatial _ hr.positive _ (lift hx)).of_le (by decide))).smul
        (rotation_generator_smooth.of_le (by simp)).contDiffAt
    exact ⟨d.interiorMagneticField t,pol.add tor,Eventually.of_forall (fun _ hy => (d.interior_field_and_current geo hm hr.positive.le).1 hy)⟩
  · intro x hx
    obtain ⟨u,hu,he⟩ := d.vacuum_poloidal_representative_of_parabolic_regularity geo htr hr hx
    obtain ⟨v,hv,hv'⟩ := P.vacuum_toroidal_representative vac hr.positive.le hx
    exact ⟨fun y => u y+v y,hu.add hv,he.and hv' |>.mono (fun _ ⟨a,b⟩ hy => congrArg₂ (·+·) (a hy) (b hy))⟩

theorem PhysicalCavitySections.matched_magnetic_field_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    {t : ℝ} (hr : d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity) :
    MatchedC1 d.conductor (d.magneticField t) :=
  P.matched_magnetic_field_of_parabolic_regularity vac hm htr hr.parabolic reg

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.matched_magnetic_field_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    {t : ℝ} (hr : d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity) :
    MatchedC1 d.conductor (d.magneticField t) :=
  P.sections.matched_magnetic_field_of_energy_regularity (d := d) vac hm htr hr reg

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalCavityParametrization.matched_magnetic_field {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    {t : ℝ} (hr : d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity) :
    MatchedC1 d.conductor (d.magneticField t) :=
  P.matched_magnetic_field_of_energy_regularity vac hm htr hr.energy reg

end Cowling
