module

public import Cowling.ClassicalJointMagnetic
public import Cowling.ClassicalOneSidedTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical time derivative is continuous on positive compact slabs,
including both traces at every interface. One-sided spatial derivatives of
the magnetic field may differ there. -/
theorem PhysicalCavitySections.magnetic_continuity_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => (d.magneticField p.1 p.2,deriv (fun t => d.magneticField t p.2) p.1)) (Icc s b ×ˢ univ) := by
  let D := d.conductor
  let V := (closure D)ᶜ
  let B (p : ℝ × E 3) := d.magneticField p.1 p.2
  let A (p : ℝ × E 3) := (B p,deriv (fun t => B (t,p.2)) p.1)
  have space (t : ℝ) (ht : 0 < t) : ∀ᶠ r in 𝓝 t, Continuous fun x => B (r,x) :=
    mem_of_superset (Ioi_mem_nhds ht) (fun r h => d.matched_field_continuous htr (le_of_lt h))
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun y hy =>
    (d.mem_lift_conductor geo y).mpr hy).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have inside : ContinuousOn A (Icc s b ×ˢ closure D) := by
    intro p hp
    have ht := hs.trans_le hp.1.1
    have hy := lift hp.2
    have pol := joint_poloidal_c1 (W := fun m => d.wInterior m.1 m.2) ((hr _ ht).interior _ hy)
    have tor : ContDiffAt ℝ 1 (fun m : ℝ × E 3 => PhysicalData.toroidalFrom (d.qInterior m.1) m.2) p := by
      simp only [toroidal_reconstruction_generator]
      have scalar : ContDiffAt ℝ 1 (fun m : ℝ × E 3 => d.qInterior m.1 (liftPhysical m.2)) p :=
        (reg.joint _ ht _ hy).comp (f := fun m : ℝ × E 3 => (m.1,liftPhysical m.2)) p
          (physical_space_time_lift_smooth.of_le (by simp)).contDiffAt
      exact scalar.smul (rotation_generator_smooth.comp contDiff_snd |>.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
    apply (field_and_time_derivative_continuous_on_side (B := B) (S := D) hp.2 (pol.add tor) (space _ ht) ?_).mono
      (prod_mono (subset_univ _) Subset.rfl)
    filter_upwards [(continuous_fst.tendsto p).eventually (Ioi_mem_nhds ht)] with q h hD
    exact (d.interior_field_and_current geo hm (le_of_lt h)).1 hD
  have outside : ContinuousOn A (Icc s b ×ˢ closure V) := by
    intro p hp
    have ht := hs.trans_le hp.1.1
    have hx : p.2 ∉ d.conductor := by
      have H := hp.2
      change p.2 ∈ closure (closure d.conductor)ᶜ at H
      rwa [geometry_vacuum_closure geo] at H
    obtain ⟨u,hu,a⟩ := d.vacuum_joint_extension_of_energy_regularity geo htr (hr _ ht) hx
    obtain ⟨v,hv,b⟩ := P.vacuum_toroidal_joint_extension vac hm htr reg ht hx
    apply (field_and_time_derivative_continuous_on_side (B := B) (S := V) hp.2 (hu.add hv) (space _ ht) ?_).mono
      (prod_mono (subset_univ _) Subset.rfl)
    exact (a.and b).mono (fun q ⟨i,j⟩ h => congrArg₂ (·+·) (i h) (j h))
  have both := inside.union_of_isClosed outside (isClosed_Icc.prod isClosed_closure) (isClosed_Icc.prod isClosed_closure)
  apply both.mono
  intro p hp
  by_cases hx : p.2 ∈ closure D
  · exact Or.inl ⟨hp.1,hx⟩
  · exact Or.inr ⟨hp.1,subset_closure hx⟩

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.magnetic_continuity_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => (d.magneticField p.1 p.2,deriv (fun t => d.magneticField t p.2) p.1)) (Icc s b ×ˢ univ) :=
  P.sections.magnetic_continuity_of_energy_regularity (d := d) vac hm htr hr reg hs

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalCavityParametrization.magnetic_field_and_derivative_continuous_slab {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => (d.magneticField p.1 p.2,deriv (fun t => d.magneticField t p.2) p.1)) (Icc s b ×ˢ univ) :=
  P.magnetic_continuity_of_energy_regularity vac hm htr (fun t ht => (hr t ht).energy) reg hs

/-- Joint right continuity at the initial slice joins the positive-time
field to its classical initial values on the whole first time slab. -/
theorem PhysicalCavitySections.initial_continuity_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    (h₀ : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2)
      (Ici (0:ℝ) ×ˢ univ) (0,x)) :
    ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) := by
  intro ⟨t,x⟩ hp
  rcases eq_or_lt_of_le hp.1.1 with rfl|ht
  · exact (h₀ x).mono (prod_mono (fun _ h => h.1) Subset.rfl)
  have hsmall := half_pos ht
  have H := (P.magnetic_continuity_of_energy_regularity vac hm htr hr reg (b := t+1) hsmall).fst
  have inter : (Icc (t/2) (t+1) ×ˢ (univ : Set (E 3))) ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  exact (H.continuousAt inter).continuousWithinAt

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.initial_continuity_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    (h₀ : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2)
      (Ici (0:ℝ) ×ˢ univ) (0,x)) :
    ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) :=
  P.sections.initial_continuity_of_energy_regularity (d := d) vac hm htr hr reg h₀

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalCavityParametrization.field_continuous_on_initial_slab {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    (h₀ : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2)
      (Ici (0:ℝ) ×ˢ univ) (0,x)) :
    ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) :=
  P.initial_continuity_of_energy_regularity vac hm htr (fun t ht => (hr t ht).energy) reg h₀

/-- On each compact positive time interval a common bound on the magnetic
time derivative over each physical ball follows from the scalar profiles. -/
theorem PhysicalCavitySections.magnetic_time_bound_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) (R : ℝ) : ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
    ‖deriv (fun r => d.magneticField r x) t‖ ≤ C := by
  obtain ⟨C,H⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E 3) R)).exists_bound_of_continuousOn
    ((P.magnetic_continuity_of_energy_regularity vac hm htr hr reg (b := b) hs).snd.mono (prod_mono Subset.rfl (subset_univ _)))
  exact ⟨C,fun t ht x hx => H (t,x) ⟨⟨ht.1.le,ht.2.le⟩,mem_closedBall_zero_iff.mpr hx⟩⟩

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.magnetic_time_bound_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) (R : ℝ) : ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
    ‖deriv (fun r => d.magneticField r x) t‖ ≤ C :=
  P.sections.magnetic_time_bound_of_energy_regularity (d := d) vac hm htr hr reg hs R

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalCavityParametrization.magnetic_time_bound {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) (R : ℝ) : ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
    ‖deriv (fun r => d.magneticField r x) t‖ ≤ C :=
  P.magnetic_time_bound_of_energy_regularity vac hm htr (fun t ht => (hr t ht).energy) reg hs R

end Cowling
