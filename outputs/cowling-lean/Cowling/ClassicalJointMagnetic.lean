module

public import Cowling.ClassicalSlabRegularity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Two joint derivatives of the potential give one joint derivative of
its reconstructed physical field, including on the rotation axis. -/
theorem joint_poloidal_c1 {W : ℝ × E 5 → ℝ} {t : ℝ} {x : E 3} (h : ContDiffAt ℝ 2 W (t,liftPhysical x)) :
    ContDiffAt ℝ 1 (fun p : ℝ × E 3 => PhysicalData.poloidalFrom (fun y => W (p.1,y)) p.2) (t,x) := by
  let L (p : ℝ × E 3) := (p.1,liftPhysical p.2)
  have hl : ContDiffAt ℝ 1 L (t,x) := (physical_space_time_lift_smooth.of_le (by simp)).contDiffAt
  have V : ContDiffAt ℝ 1 (W ∘ L) (t,x) := (h.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).comp (f := L) (t,x) hl
  have F (i : Fin 5) : ContDiffAt ℝ 1 (fun p : ℝ × E 3 => spatialPartial i (fun y => W (p.1,y)) (liftPhysical p.2)) (t,x) := by
    have ds := (h.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := ((0:ℝ),EuclideanSpace.single i (1:ℝ))))
    apply (ds.comp (f := L) (t,x) hl).congr_of_eventuallyEq
    filter_upwards [hl.continuousAt.tendsto.eventually (h.eventually (by decide))] with p hp
    exact space_slice_jet (t := p.1) (y := liftPhysical p.2) (hp.differentiableAt (by decide)) i
  have X (i : Fin 3) : ContDiffAt ℝ 1 (fun p : ℝ × E 3 => p.2 i) (t,x) :=
    ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffAt
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact (X 0).neg.mul (F 4)
  · exact (X 1).neg.mul (F 4)
  · exact (((contDiffAt_const (c := (2:ℝ))).mul V).add ((X 0).mul (F 0))).add ((X 1).mul (F 1))

/-- At each point on the vacuum side the first space-time jet of the
poloidal field is represented by the smooth vacuum potential. -/
theorem PhysicalData.vacuum_joint_extension_of_energy_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (hr : d.PoloidalEnergyRegularity t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : ℝ × E 3 → E 3, ContDiffAt ℝ 1 u (t,x) ∧ ∀ᶠ p in 𝓝 (t,x), p.2 ∉ closure d.conductor → u p = d.poloidalField p.1 p.2 := by
  by_cases hc : liftPhysical x ∈ closure d.conductor5
  · have wall : liftPhysical x ∈ frontier d.conductor5 := by
      rw [(d.lifted_conductor_open_bounded geo).1.frontier_eq]
      exact ⟨hc,fun h => hx ((d.mem_lift_conductor geo x).mp h)⟩
    obtain ⟨W,hW,he⟩ := hr.exterior ⟨_,wall⟩
    refine ⟨_,joint_poloidal_c1 hW,?_⟩
    have H := d.poloidal_vacuum_first_jets htr hr.positive (hW.of_le (by decide)) he
    filter_upwards [(physical_space_time_lift_smooth.continuous.tendsto (t,x)).eventually H] with p hp hxv
    obtain ⟨a,b⟩ := hp (subset_closure (physical_meridian_vacuum d p.2 (meridional_point_in_vacuum d geo hxv)))
    change W (p.1,liftPhysical p.2) = d.w p.1 (liftPhysical p.2) at a
    change fderiv ℝ (fun y => W (p.1,y)) (liftPhysical p.2) = fderiv ℝ (d.w p.1) (liftPhysical p.2) at b
    simp only [PhysicalData.poloidalField,PhysicalData.poloidalFrom,spatialPartial,a,b]
  · exact ⟨_,joint_poloidal_c1 (W := fun m => d.w m.1 m.2) (hr.vacuum _ hc),Eventually.of_forall (fun _ _ => rfl)⟩

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalData.vacuum_poloidal_joint_extension (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (hr : d.CurrentSliceRegularity t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : ℝ × E 3 → E 3, ContDiffAt ℝ 1 u (t,x) ∧ ∀ᶠ p in 𝓝 (t,x), p.2 ∉ closure d.conductor → u p = d.poloidalField p.1 p.2 :=
  d.vacuum_joint_extension_of_energy_regularity geo htr hr.energy hx

/-- Each toroidal cavity has a joint extension through its wall at positive
radii. The Faraday circulation is recovered from a fixed point of its wall. -/
theorem PhysicalCavitySections.vacuum_toroidal_joint_extension {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (reg : d.ToroidalPowerRegularity)
    {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : ℝ × E 3 → E 3, ContDiffAt ℝ 1 u (t,x) ∧ ∀ᶠ p in 𝓝 (t,x), p.2 ∉ closure d.conductor → u p = d.toroidalField p.1 p.2 := by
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
    let u (p : ℝ × E 3) := (c.amplitude j p.1/rhoSquared3 p.2) • rotationGenerator p.2
    have rc : ContDiff ℝ 1 rhoSquared3 := by unfold rhoSquared3; fun_prop
    have vc : ContDiff ℝ 1 rotationGenerator := rotation_generator_smooth.of_le (by simp)
    have amp := P.amplitude_time_c1 vac htr hm reg j ht
    refine ⟨u,((amp.comp (t,x) contDiffAt_fst).div (rc.comp contDiff_snd).contDiffAt (hr.trans_le (gap x hxV)).ne').smul (vc.comp contDiff_snd).contDiffAt,?_⟩
    filter_upwards [(continuous_snd.tendsto (t,x)).eventually (hU.mem_nhds hxU),
      (continuous_fst.tendsto (t,x)).eventually (Ioi_mem_nhds ht)] with p hy ht' hyD
    let y := p.2
    have hyV := vmem hy hyD
    have hrj : y ∈ revolvedDomain (c.crossSection j) := by rwa [rev,hj]
    have hq := (vac p.1 (le_of_lt ht') (liftPhysical y) (physical_meridian_vacuum d y (meridional_point_in_vacuum d geo hyD))).1 j
      ((physical_meridian_lift_coordinates y).1.symm ▸ hrj)
    change u (p.1,y) = d.toroidalField p.1 y
    simp only [u,PhysicalData.toroidalField,toroidal_reconstruction_generator,hq,slice_radius]
  · refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards [(continuous_snd.tendsto (t,x)).eventually (hU.mem_nhds hxU),
      (continuous_fst.tendsto (t,x)).eventually (Ioi_mem_nhds ht)] with p hy ht' hyD
    let y := p.2
    have hq := (vac p.1 (le_of_lt ht') (liftPhysical y) (physical_meridian_vacuum d y (meridional_point_in_vacuum d geo hyD))).2
    have no (j) (he : meridian5 (liftPhysical y) ∈ c.crossSection j) : False := by
      have hrev : y ∈ revolvedDomain (c.crossSection j) := by
        change physicalMeridian y ∈ c.crossSection j
        rwa [(physical_meridian_lift_coordinates y).1] at he
      rw [rev] at hrev
      have hc := ((mem_toroidalCavities geo).mp (P.component j).property).1
      exact active ⟨j,(vacuum_component_of_point hc hrev).symm.trans (H y hy hyD)⟩
    change 0 = d.toroidalField p.1 y
    simp [PhysicalData.toroidalField,toroidal_reconstruction_generator,hq no]

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.vacuum_toroidal_joint_extension {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (reg : d.ToroidalPowerRegularity)
    {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : ℝ × E 3 → E 3, ContDiffAt ℝ 1 u (t,x) ∧ ∀ᶠ p in 𝓝 (t,x), p.2 ∉ closure d.conductor → u p = d.toroidalField p.1 p.2 :=
  P.sections.vacuum_toroidal_joint_extension (d := d) vac hm htr reg ht hx

end Cowling
