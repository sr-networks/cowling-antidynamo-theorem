module

public import Cowling.ClassicalInitialTraceTheorem

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Spatially local continuity at the initial slab and an integrable
envelope for the time derivative outside one ball yield the strong initial
energy trace. The initial current and the derivative inside the ball play
no role. -/
theorem strong_initial_trace_from_exterior {f : ℝ → E 3 → E 3} {R : ℝ} {D : E 3 → ℝ}
    (h₀ : MemLp (f 0) 2 volume) (hD : MemLp D 2 volume) (hpos : ∀ x, 0 ≤ D x)
    (hc : ContinuousOn (fun p : ℝ × E 3 => f p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (hd : ∀ x : E 3, R < ‖x‖ → ∀ t ∈ Ioo (0:ℝ) 1, ∃ b : E 3, HasDerivAt (fun r => f r x) b t ∧ ‖b‖ ≤ D x) :
    ContinuousWithinAt (fun t => realizedField (f t)) (Ici 0) 0 := by
  classical
  let S := closedBall (0 : E 3) R
  obtain ⟨C,H⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E 3) R)).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  let V := S.indicator (fun _ => |C|)
  let U (x : E 3) := V x + ‖f 0 x‖ + D x
  have hV : MemLp V 2 volume := memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
    (.inr measure_closedBall_lt_top.ne)
  have hU : MemLp U 2 volume := (hV.add h₀.norm).add hD
  have time (x : E 3) : ContinuousOn (fun t => f t x) (Icc 0 1) := hc.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,mem_univ _⟩)
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) (x : E 3) : ‖f t x‖ ≤ U x := by
    by_cases hx : x ∈ S
    · simp only [U,V,indicator_of_mem hx]
      linarith only [H (t,x) ⟨ht,hx⟩,le_abs_self C,norm_nonneg (f 0 x),hpos x]
    · have hx' : R < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
      have step := closed_slab_difference (by norm_num : (0:ℝ) < 1) (time x)
        (du := fun t => deriv (fun r => f r x) t) (fun r hr => by
          obtain ⟨v,hv,hv'⟩ := hd x hx' r hr
          rw [hv.deriv]; exact ⟨hv,hv'⟩) (s := 0) ⟨le_rfl,by norm_num⟩ ht
      rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at step
      simp only [U,V,indicator_of_notMem hx,zero_add]
      linarith only [norm_le_norm_sub_add (f t x) (f 0 x),step,mul_le_mul_of_nonneg_left ht.2 (hpos x)]
  have spatial (t : ℝ) (ht : t ∈ Icc 0 1) : Continuous (f t) := by
    have h := hc.comp (continuous_const.prodMk continuous_id).continuousOn (s := (univ : Set (E 3)))
      (fun x _ => ⟨ht,mem_univ x⟩)
    exact continuousOn_univ.mp h
  have trace := realized_continuousOn hU (fun t ht => (spatial t ht).aestronglyMeasurable)
    (fun t ht => ae_of_all _ (bound t ht)) (ae_of_all _ time) 0 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,by norm_num⟩)
  simpa only [ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ) < 1)] using trace

/-- The exterior harmonic falloff for the differentiated potential on
the initial slab converts classical continuity of the physical field into
a strong energy trace. The compact ball may enclose arbitrary cavities. -/
theorem PhysicalCavitySections.initial_trace_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (hB : ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    {K R : ℝ} (hK : 0 ≤ K) (far : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ContinuousWithinAt d.magneticTrajectory (Ici 0) 0 := by
  obtain ⟨A,hA⟩ := ordinary_far_field geo c (fun j => (P.domains.cavity j).2.1)
  let radius := max A R
  let wt (t : ℝ) (y : E 5) := deriv (fun r => d.w r y) t
  let outer (t : ℝ) (x : E 3) := if radius < ‖x‖ then PhysicalData.poloidalFrom (wt t) x else 0
  obtain ⟨D,hD,bound⟩ := exterior_poloidal_envelope (S := Ioo (0:ℝ) 1) (f := outer) (u := wt)
    (R := radius) (C := 0) hK (fun t _ x hx => by simp [outer,not_lt.mpr hx])
    (fun t ht x hx => ⟨ite_eq_left hx,far t ht x (lt_of_le_of_lt (le_max_right ..) hx)⟩)
  apply strong_initial_trace_from_exterior (f := d.magneticField) (R := radius)
    ((memLp_two_iff_integrable_sq_norm (d.matched_field_continuous htr le_rfl).aestronglyMeasurable).mpr h₀)
    hD (fun x => (norm_nonneg _).trans (bound (1/2) ⟨by norm_num,by norm_num⟩ x)) hB
  intro x hx t ht
  obtain ⟨hcl,hcv⟩ := hA x (lt_of_le_of_lt (le_max_left ..) hx)
  have pol := poloidal_component_faraday d (d.poloidal_joint_off_wall_of_energy_regularity geo hm (hr t ht.1) (fun h => hcl (frontier_subset_closure h)))
  have tor := ordinary_toroidal_time_derivative d geo c vac ht.1 hcl hcv
  have reg := d.matched_time_derivative_of_energy_regularity geo hm htr (hr t ht.1)
  refine ⟨_,pol.add tor,?_⟩
  simpa only [PhysicalData.poloidalElectric,curl_toroidal_reconstruction (reg.differentiable (by decide) _),add_zero,outer,ite_eq_left hx,wt]
    using bound t ht x

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.initial_trace_of_energy_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hr : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (hB : ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    {K R : ℝ} (hK : 0 ≤ K) (far : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ContinuousWithinAt d.magneticTrajectory (Ici 0) 0 :=
  P.sections.initial_trace_of_energy_regularity (d := d) vac hm htr hr h₀ hB hK far

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalCavityParametrization.initial_energy_trace {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (hB : ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    {K R : ℝ} (hK : 0 ≤ K) (far : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ContinuousWithinAt d.magneticTrajectory (Ici 0) 0 :=
  P.initial_trace_of_energy_regularity vac hm htr (fun t ht => (hr t ht).energy) h₀ hB hK far

end Cowling
