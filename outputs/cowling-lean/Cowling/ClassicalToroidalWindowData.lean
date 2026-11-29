module

public import Cowling.ClassicalCavityAmplitudeDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- On the conductor the lifted toroidal square integral equals pi times
the physical toroidal magnetic energy there. The total magnetic energy bounds it. -/
theorem PhysicalData.lifted_toroidal_square (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {t : ℝ} (ht : 0 ≤ t) (hB : d.HasFiniteMagneticEnergy t) :
    IntegrableOn (fun y => (d.qInterior t y)^2) d.conductor5 ∧
      (∫ y in d.conductor5, (d.qInterior t y)^2) = Real.pi*(∫ x in d.conductor, ‖d.toroidalField t x‖^2) ∧
      (∫ y in d.conductor5, (d.qInterior t y)^2) ≤ Real.pi*d.magneticEnergy t := by
  let g := fun x : E 3 => rhoSquared3 x*(d.q t (liftPhysical x))^2
  have gg (x : E 3) : g x = ‖d.toroidalField t x‖^2 := by
    rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,norm_smul,mul_pow,rotationGenerator_norm_sq,
      Real.norm_eq_abs,sq_abs,mul_comm]
  have h₀ (x : E 3) : 0 ≤ g x := (gg x).symm ▸ sq_nonneg _
  have small (x : E 3) : g x ≤ ‖d.magneticField t x‖^2 :=
    (gg x).le.trans ((le_add_of_nonneg_left (sq_nonneg (‖d.poloidalField t x‖))).trans_eq (d.magneticField_norm_sq t x).symm)
  have hL : Continuous liftPhysical := physicalLiftLinear.continuous.congr physicalLiftLinear_apply
  have gc : Continuous g := (show Continuous rhoSquared3 by unfold rhoSquared3; fun_prop).mul (((htr t ht).2.comp hL).pow 2)
  have gi : Integrable g := hB.mono' gc.aestronglyMeasurable (ae_of_all _ (fun x => by
    change ‖g x‖ ≤ ‖d.magneticField t x‖^2
    rw [Real.norm_of_nonneg (h₀ x)]; exact small x))
  obtain ⟨hi,eq⟩ := d.lifted_conductor_integral geo (((htr t ht).2.pow 2).continuousOn)
    (fun y _ p hρ hz => congrArg (· ^ (2:ℕ)) ((hs t ht).2.1 p y hρ hz)) gi.integrableOn
  have qeq : EqOn (fun y => (d.q t y)^2) (fun y => (d.qInterior t y)^2) d.conductor5 :=
    fun y hy => congrArg (· ^ (2:ℕ)) (hm t ht y (subset_closure hy)).2.symm
  have ho := (d.lifted_conductor_open_bounded geo).1
  change (∫ y in d.conductor5, (d.q t y)^2) = Real.pi*(∫ x in d.conductor, g x) at eq
  rw [setIntegral_congr_fun ho.measurableSet qeq] at eq
  change (∫ y in d.conductor5, (d.qInterior t y)^2) = Real.pi*(∫ x in d.conductor, g x) at eq
  refine ⟨hi.congr_fun qeq ho.measurableSet,eq.trans (congrArg (Real.pi*·) (setIntegral_congr_fun geo.isOpen.measurableSet (fun x _ => gg x))),?_⟩
  exact eq.le.trans (mul_le_mul_of_nonneg_left ((integral_mono gi.integrableOn hB.integrableOn small).trans
    (setIntegral_le_integral hB (ae_of_all _ fun _ => sq_nonneg _))) Real.pi_pos.le)

/-- Magnetic matching transfers the closed-vacuum decay estimate to the
conductor-side trace on the whole wall, including all absorbing components. -/
theorem PhysicalCavitySections.toroidal_wall_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (energy : EnergyConclusion d) :
    UniformExpBoundFrom d.qInterior (frontier d.conductor5) 0 := by
  obtain ⟨K,σ,hK,hσ,H⟩ := P.toroidal_vacuum_bound vac htr energy
  have hf := smooth_vacuum_frontier (d.lifted_conductor_open_bounded geo).1 geo.liftedBoundary
  refine ⟨K,σ,hK,hσ,?_⟩
  intro t ht x hx
  rw [(hm t ht x (frontier_subset_closure hx)).2]
  exact H t ht x (frontier_subset_closure (hf.symm ▸ hx))

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.toroidal_wall_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (energy : EnergyConclusion d) :
    UniformExpBoundFrom d.qInterior (frontier d.conductor5) 0 :=
  P.sections.toroidal_wall_decay (d := d) vac htr hm energy

end Cowling
