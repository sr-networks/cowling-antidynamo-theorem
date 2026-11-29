module

public import Cowling.ClassicalOneSidedTheorem
public import Cowling.ClassicalPhysicalTheoremOne

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical exterior estimates uniformly bound the reconstructed field in the far vacuum. -/
theorem poloidal_reconstruction_exterior_bound {f : E 5 → ℝ} {x : E 3} {K : ℝ} (hK : 0 ≤ K)
    (h : |f (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient f (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ‖PhysicalData.poloidalFrom f x‖ ≤ 6*K := by
  have den : 0 < 1+‖x‖ := by positivity
  have h₁ : 1 ≤ 1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have D : 2*(K/(1+‖x‖)^3)+4*‖x‖*(K/(1+‖x‖)^4) ≤ 6*K/(1+‖x‖)^3 := by
    field_simp
    nlinarith only [hK]
  have H := (poloidal_reconstruction_bound f x).trans ((add_le_add (mul_le_mul_of_nonneg_left h.1 (by norm_num))
    (mul_le_mul_of_nonneg_left h.2 (by positivity))).trans D)
  exact H.trans (div_le_self (by positivity) (one_le_pow₀ h₁))

/-- A finite bound on the first two units of time extends the eventual pointwise
estimate to time zero with the same decay rate. -/
theorem PhysicalData.pointwise_with_bounded_initial_slab (d : PhysicalData) (strong : StrongConclusion d)
    {M : ℝ} (hM : 0 ≤ M)
    (early : ∀ t ∈ Icc (0:ℝ) 2, (∀ x, ‖d.magneticField t x‖ ≤ M) ∧
      ∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ M) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ),
      (∀ x, ‖d.magneticField t x‖ ≤ A*Real.exp (-σ*t)) ∧
      (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ A*Real.exp (-σ*t)) := by
  obtain ⟨C,σ,hC,hσ,late⟩ := strong
  let N := max C (M*Real.exp (2*σ))
  refine ⟨N,σ,hC.trans (le_max_left ..),hσ,?_⟩
  intro t ht
  by_cases h : 2 ≤ t
  · have H := mul_le_mul_of_nonneg_right (le_max_left C (M*Real.exp (2*σ))) (Real.exp_pos (-σ*t)).le
    exact ⟨fun x => ((late t h).1 x).trans H,fun x hx => ((late t h).2 x hx).trans H⟩
  have win := early t ⟨ht,(lt_of_not_ge h).le⟩
  have scale : 1 ≤ Real.exp (2*σ)*Real.exp (-σ*t) := by
    rw [←Real.exp_add,Real.one_le_exp_iff]; nlinarith only [mul_nonneg hσ.le (sub_nonneg.mpr (lt_of_not_ge h).le)]
  have H : M ≤ N*Real.exp (-σ*t) := calc
    M ≤ M*(Real.exp (2*σ)*Real.exp (-σ*t)) := le_mul_of_one_le_right hM scale
    _ = (M*Real.exp (2*σ))*Real.exp (-σ*t) := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
  exact ⟨fun x => (win.1 x).trans H,fun x hx => (win.2 x hx).trans H⟩

/-- If the conductor current also has a continuous right trace on every wall at
time zero, the classical pointwise estimate holds on the entire initial slab.
The exterior field bound follows from the physical falloff and the field at time two. -/
theorem PhysicalCavitySections.pointwise_from_smooth_initial_trace {d : PhysicalData} {geo : Geometry d.conductor} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) (hs : d.AxisymmetricData) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (j₀ : ∀ x ∈ closure d.conductor, ContinuousWithinAt (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2)
      (Ici (0:ℝ) ×ˢ closure d.conductor) (0,x))
    {K R : ℝ} (hK : 0 ≤ K) (far : ∀ t ∈ Ioo (0:ℝ) 2, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (strong : StrongConclusion d) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ),
      (∀ x, ‖d.magneticField t x‖ ≤ A*Real.exp (-σ*t)) ∧
      (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ A*Real.exp (-σ*t)) := by
  obtain ⟨C,σ,hC,hσ,late⟩ := strong
  have bcont := continuousOn_closed_initial_slab (T := 2) (fun x _ => initial x)
    (fun a ha b => (P.magnetic_continuity_of_energy_regularity vac hm htr w q (b := b) ha).fst)
  have jcont := continuousOn_closed_initial_slab (T := 2) j₀
    (fun a ha b => d.current_continuous_of_energy_regularity geo hs w q (b := b) ha)
  obtain ⟨A,hA⟩ := ordinary_far_field geo c (fun j => (P.domains.cavity j).2.1)
  let cut := max A R
  obtain ⟨B,HB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E 3) cut)).exists_bound_of_continuousOn
    (bcont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨J,HJ⟩ := (isCompact_Icc.prod geo.bounded.isCompact_closure).exists_bound_of_continuousOn jcont
  let M := max (max |B| |J|) (12*K+C*Real.exp (-σ*2))
  have hM : 0 ≤ M := (abs_nonneg B).trans ((le_max_left ..).trans (le_max_left ..))
  have early (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : (∀ x, ‖d.magneticField t x‖ ≤ M) ∧ ∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ M := by
    refine ⟨?_,fun x hx => (HJ (t,x) ⟨ht,hx⟩).trans ((le_abs_self J).trans ((le_max_right ..).trans (le_max_left ..)))⟩
    intro x
    by_cases hx : ‖x‖ ≤ cut
    · exact (HB (t,x) ⟨ht,mem_closedBall_zero_iff.mpr hx⟩).trans ((le_abs_self B).trans ((le_max_left ..).trans (le_max_left ..)))
    have outside := lt_of_not_ge hx
    obtain ⟨hcl,hcv⟩ := hA x (lt_of_le_of_lt (le_max_left ..) outside)
    have time : ContinuousOn (fun s => d.magneticField s x) (Icc (0:ℝ) 2) :=
      bcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
    have diff (s : ℝ) (h : s ∈ Ioo (0:ℝ) 2) : HasDerivAt (fun r => d.magneticField r x)
        (PhysicalData.poloidalFrom (fun y => deriv (fun r => d.w r y) s) x) s := by
      have pol := poloidal_component_faraday d (d.poloidal_joint_off_wall_of_energy_regularity geo hm (w s h.1)
        (fun f => hcl (frontier_subset_closure f)))
      have tor := ordinary_toroidal_time_derivative d geo c vac h.1 hcl hcv
      have reg := d.matched_time_derivative_of_energy_regularity geo hm htr (w s h.1)
      have total : HasDerivAt (fun r => d.magneticField r x) (curl3 (d.poloidalElectric s) x + 0) s := pol.add tor
      simpa only [PhysicalData.poloidalElectric,curl_toroidal_reconstruction (reg.differentiable (by decide) _),add_zero] using total
    have step := closed_slab_difference (by norm_num : (0:ℝ) < 2) time (fun s h => ⟨diff s h,
      poloidal_reconstruction_exterior_bound hK (far s h x (lt_of_le_of_lt (le_max_right ..) outside))⟩)
      (s := 2) ⟨by norm_num,le_rfl⟩ ht
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2)] at step
    apply le_trans _ (le_max_right ..)
    linarith only [norm_le_norm_sub_add (d.magneticField t x) (d.magneticField 2 x),step,(late 2 le_rfl).1 x,mul_nonneg hK ht.1]
  exact d.pointwise_with_bounded_initial_slab ⟨C,σ,hC,hσ,late⟩ hM early

/-- For compatible smooth initial data, the scalar equations and actual cavity flux
laws give the pointwise field and current estimates starting at time zero. Initial
compatibility here includes joint continuity of the conductor current from the right. -/
theorem PhysicalData.classical_pointwise_from_smooth_initial_data (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ) (hs : d.AxisymmetricData)
    (meas : d.MeasurableCoefficients)
    {η₀ η₁ k : ℝ} (hc : ConductorSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (he : d.VacuumHarmonicity) (hq : d.ToroidalEquation)
    (vac : d.ComponentVacuumToroidalValues (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (law : d.ComponentFaradayEquation (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (w : d.PoloidalCurrentRegularity) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (j₀ : ∀ x ∈ closure d.conductor, ContinuousWithinAt
      (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Ici (0:ℝ) ×ˢ closure d.conductor) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ),
      (∀ x, ‖d.magneticField t x‖ ≤ A*Real.exp (-σ*t)) ∧
      (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ A*Real.exp (-σ*t)) := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  have strong := (d.classical_theorem_one_from_one_sided_derivatives ho hb hconn rot wall liftWall C hs meas
    hc hm htr hdiv hv hp he hq vac law w reg hΩ h₀ initial hfield hfar).1.2
  obtain ⟨K,R,hK,H⟩ := hfar 2 (by norm_num)
  apply (physicalCavityFamily.sections geo C).pointwise_from_smooth_initial_trace hs
    (physicalCavityFamily.vacuum_values_of_components geo vac) hm htr _ reg initial j₀ hK H strong
  intro t ht
  refine ⟨ht,fun x hx => (w.conductor t ht x hx).point.lower,fun x hx => (w.vacuum t ht x hx).point.lower,?_⟩
  intro y
  obtain ⟨W,hW,h⟩ := w.wall t ht y
  exact ⟨W,hW.point.lower,h⟩

/-- Compactness bounds the conductor field and current on the initial slab for
compatible smooth data. In the far vacuum the toroidal field vanishes, and the
poloidal bound from positive times passes to the initial right trace. -/
theorem PhysicalCavitySections.pointwise_from_parabolic_initial_trace {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (hs : d.AxisymmetricData) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (w : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (q : d.ToroidalPowerRegularity)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (j₀ : ∀ x ∈ closure d.conductor, ContinuousWithinAt (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2)
      (Ici (0:ℝ) ×ˢ closure d.conductor) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) (strong : StrongConclusion d) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ),
      (∀ x, ‖d.magneticField t x‖ ≤ A*Real.exp (-σ*t)) ∧
      (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ A*Real.exp (-σ*t)) := by
  have bcont := continuousOn_closed_initial_slab (T := 2) (fun x _ => initial x)
    (fun a ha b => P.magnetic_continuity_of_parabolic_regularity vac hm htr w q (b := b) ha)
  have jcont := continuousOn_closed_initial_slab (T := 2) j₀
    (fun a ha b => d.current_continuous_of_parabolic_regularity geo hs w q (b := b) ha)
  obtain ⟨F,R,hF,tail⟩ := d.uniform_poloidal_exterior_bound htr hfield time (by norm_num : (0:ℝ) < 2)
  obtain ⟨S,tor⟩ := P.toroidal_field_compact_slab vac
  let cut := max R S
  obtain ⟨B,HB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E 3) cut)).exists_bound_of_continuousOn
    (bcont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨J,HJ⟩ := (isCompact_Icc.prod geo.bounded.isCompact_closure).exists_bound_of_continuousOn jcont
  let M := max (max |B| |J|) F
  apply d.pointwise_with_bounded_initial_slab strong (hF.trans (le_max_right ..) : 0 ≤ M)
  intro t ht
  refine ⟨?_,fun x hx => (HJ (t,x) ⟨ht,hx⟩).trans ((le_abs_self J).trans ((le_max_right ..).trans (le_max_left ..)))⟩
  intro x
  by_cases hx : ‖x‖ ≤ cut
  · exact (HB (t,x) ⟨ht,mem_closedBall_zero_iff.mpr hx⟩).trans ((le_abs_self B).trans ((le_max_left ..).trans (le_max_left ..)))
  have outside := lt_of_not_ge hx
  have pos (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 2) : ‖d.magneticField s x‖ ≤ F := by
    rw [PhysicalData.magneticField,tor s hs.1.le x (lt_of_le_of_lt (le_max_right ..) outside),add_zero]
    exact (tail s hs x (lt_of_le_of_lt (le_max_left ..) outside)).trans
      (div_le_self hF (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  apply le_trans _ (le_max_right ..)
  rcases eq_or_lt_of_le ht.1 with rfl|ht₀
  · have right : ContinuousWithinAt (fun s : ℝ => d.magneticField s x) (Ioi (0:ℝ)) 0 :=
      (initial x).comp (f := fun s : ℝ => (s,x)) (x := (0:ℝ)) (s := Ioi (0:ℝ))
        (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
        (fun s hs => ⟨le_of_lt hs,mem_univ x⟩)
    apply le_of_tendsto right.norm.tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 2))] with s hs hs'
    exact pos s ⟨hs,le_of_lt hs'⟩
  · exact pos t ⟨ht₀,ht.2⟩

/-- For smooth initial data compatible with the field and current traces, the
classical pointwise conclusion holds at every nonnegative time under the same
positive-time regularity as Theorem 1. -/
theorem PhysicalData.classical_theorem_one_with_smooth_initial_data (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ) (hs : d.AxisymmetricData)
    (meas : d.MeasurableCoefficients)
    {η₀ η₁ k : ℝ} (hc : ConductorSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (he : d.VacuumHarmonicity) (hq : d.ToroidalEquation)
    (vac : d.ComponentVacuumToroidalValues (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (law : d.ComponentFaradayEquation (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (w : d.PoloidalConductorRegularity) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (j₀ : ∀ x ∈ closure d.conductor, ContinuousWithinAt
      (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Ici (0:ℝ) ×ˢ closure d.conductor) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ),
      (∀ x, ‖d.magneticField t x‖ ≤ A*Real.exp (-σ*t)) ∧
      (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ A*Real.exp (-σ*t)) := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  have strong := (d.classical_theorem_one ho hb hconn rot wall liftWall C hs meas hc hm htr hdiv hv
    hp he hq vac law w reg hΩ h₀ initial hfield time).1.2
  exact (physicalCavityFamily.sections geo C).pointwise_from_parabolic_initial_trace hs
    (physicalCavityFamily.vacuum_values_of_components geo vac) hm htr w.parabolic reg initial j₀ hfield time strong

end Cowling
