module

public import Cowling.ClassicalMagneticMatching

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The space-time pullback to physical coordinates is a smooth linear map. -/
theorem physical_space_time_lift_smooth : ContDiff ℝ ∞ (fun p : ℝ × E 3 => (p.1,liftPhysical p.2)) := by
  simp_rw [←physicalLiftLinear_apply]
  exact contDiff_fst.prodMk (physicalLiftLinear.contDiff.comp contDiff_snd)

/-- The spatial jet of the scalar profile reconstructs a continuous physical
poloidal field when the profile is jointly continuously differentiable. -/
theorem joint_poloidal_continuousAt {W : ℝ × E 5 → ℝ} {t : ℝ} {x : E 3}
    (h : ContDiffAt ℝ 1 W (t,liftPhysical x)) :
    ContinuousAt (fun p : ℝ × E 3 => PhysicalData.poloidalFrom (fun y => W (p.1,y)) p.2) (t,x) := by
  let L (p : ℝ × E 3) := (p.1,liftPhysical p.2)
  have hl : ContinuousAt L (t,x) := physical_space_time_lift_smooth.continuous.continuousAt
  have V := h.continuousAt.comp (f := L) hl
  have G := (joint_spatial_gradient_continuousAt h).comp (f := L) hl
  have F (i : Fin 5) := (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).continuous.continuousAt.comp G
  have X (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.continuousAt.comp (continuousAt_snd (p := (t,x)))
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  apply e.continuous.continuousAt.comp (f := fun p : ℝ × E 3 => fun i => PhysicalData.poloidalFrom (fun y => W (p.1,y)) p.2 i)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (X 0).neg.mul (F 4)
  · exact (X 1).neg.mul (F 4)
  · exact (((continuousAt_const (y := (2:ℝ))).mul V).add ((X 0).mul (F 0))).add ((X 1).mul (F 1))

/-- The conductor-side curl is continuous up to every wall on compact
intervals of positive time. This follows from the scalar regularity there. -/
theorem PhysicalData.current_continuous_of_parabolic_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs₀ : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc s b ×ˢ closure d.conductor) := by
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx =>
    (d.mem_lift_conductor geo x).mpr hx).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  let L (p : ℝ × E 3) := (p.1,liftPhysical p.2)
  let Z (p : ℝ × E 5) := laplacian (d.wInterior p.1) p.2
  let T (p : ℝ × E 3) := PhysicalData.poloidalFrom (d.qInterior p.1) p.2
  apply ContinuousOn.congr (f := fun p : ℝ × E 3 => (-(Z (L p))) • rotationGenerator p.2+T p)
  · intro p hp
    have ht := hs₀.trans_le hp.1.1
    have hy := lift hp.2
    have hZ : ContinuousAt Z (L p) := (hr p.1 ht).laplacian _ hy
    exact (((hZ.comp (f := L) physical_space_time_lift_smooth.continuous.continuousAt).neg.smul
      (rotation_generator_smooth.continuous.comp continuous_snd).continuousAt).add
      (joint_poloidal_continuousAt (W := fun m => d.qInterior m.1 m.2) (reg.joint _ ht _ hy))).continuousWithinAt
  · intro p hp
    have ht := hs₀.trans_le hp.1.1
    have hy := lift hp.2
    exact (classical_current_decomposition d (hs _ ht.le).2.2.1
      ((hr _ ht).spatial _ hy) ((reg.spatial _ ht _ hy).differentiableAt (by decide))).1

theorem PhysicalData.current_continuous_of_energy_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs₀ : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc s b ×ˢ closure d.conductor) :=
  d.current_continuous_of_parabolic_regularity geo hs (fun t ht => (hr t ht).parabolic) reg hs₀

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalData.current_continuous_on_positive_slab (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs₀ : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc s b ×ˢ closure d.conductor) :=
  d.current_continuous_of_energy_regularity geo hs (fun t ht => (hr t ht).energy) reg hs₀

/-- At each nonnegative time the vacuum falloff of the potential and its
gradient implies finite three-dimensional magnetic energy, including the
whole exterior and the bounded toroidal cavities. -/
theorem PhysicalCavitySections.finite_energy_of_poloidal_falloff {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) {t : ℝ} (ht : 0 ≤ t) {K R : ℝ} (hK : 0 ≤ K)
    (far : ∀ x : E 3, R < ‖x‖ → |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) : d.HasFiniteMagneticEnergy t := by
  obtain ⟨A,hA⟩ := ordinary_far_field geo c (fun j => (P.domains.cavity j).2.1)
  have cont := d.matched_field_continuous htr ht
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E 3) (max A R)).exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨U,hU,H⟩ := exterior_poloidal_envelope (S := {t}) (f := d.magneticField) (u := d.w)
    (R := max A R) (C := C) hK (fun s hs x hx => (mem_singleton_iff.mp hs) ▸ hC x (mem_closedBall_zero_iff.mpr hx))
    (fun s hs x hx => by
      obtain rfl := mem_singleton_iff.mp hs
      obtain ⟨hcl,hc⟩ := hA x (lt_of_le_of_lt (le_max_left ..) hx)
      have hz := physical_meridian_vacuum d x (meridional_point_in_vacuum d geo hcl)
      have q := (vac s ht _ hz).2 (fun j hj => hc j (show physicalMeridian x ∈ c.crossSection j by
        rwa [←(physical_meridian_lift_coordinates x).1]))
      refine ⟨?_,far x (lt_of_le_of_lt (le_max_right ..) hx)⟩
      rw [PhysicalData.magneticField,PhysicalData.toroidalField,toroidal_reconstruction_generator,q,zero_smul,add_zero]
      rfl)
  exact (memLp_two_iff_integrable_sq_norm cont.aestronglyMeasurable).mp
    (hU.mono' cont.aestronglyMeasurable (ae_of_all _ (H t (mem_singleton t))))

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.finite_energy_of_poloidal_falloff {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) {t : ℝ} (ht : 0 ≤ t) {K R : ℝ} (hK : 0 ≤ K)
    (far : ∀ x : E 3, R < ‖x‖ → |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) : d.HasFiniteMagneticEnergy t :=
  P.sections.finite_energy_of_poloidal_falloff (d := d) vac htr ht hK far

end Cowling
