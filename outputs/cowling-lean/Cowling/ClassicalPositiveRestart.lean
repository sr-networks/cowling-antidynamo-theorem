module

public import Cowling.ClassicalMagneticMatching
public import Cowling.WeakPositiveRestartTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Restarting all physical profiles at a fixed time preserves their
spatial reconstructions and translates the induced weak coefficients. -/
def PhysicalData.after (d : PhysicalData) (s : ℝ) : PhysicalData :=
  ⟨d.conductor,fun r => d.w (r+s),fun r => d.q (r+s),fun r => d.wInterior (r+s),
    fun r => d.qInterior (r+s),fun r => d.eta (r+s),fun r => d.a (r+s),fun r => d.vz (r+s),fun r => d.omega (r+s)⟩

/-- On any positive time interval the scalar equations produce a Faraday
solution starting from its left endpoint. Local magnetic derivative and
current bounds are used only on compact intervals bounded away from zero. -/
theorem PhysicalData.faraday_restart_from_periods (d : PhysicalData) (geo : Geometry d.conductor)
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L)
    (hi : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (law : ∀ t > (0:ℝ), CavityFaradayPeriods d c t) (vac : c.VacuumToroidalValues d)
    (hmatch : ∀ t > (0:ℝ), MatchedC1 d.conductor (d.magneticField t))
    (hreg : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x))
    (hjoint : ∀ t > (0:ℝ), ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt
      (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ∀ t > (0:ℝ), ContDiff ℝ 1 (fun y => deriv (fun r => d.w r y) t))
    {s : ℝ} (hs₀ : 0 < s) (hinit : d.HasFiniteMagneticEnergy s)
    (hnear : ∀ b > s, ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun r => d.magneticField r x) t‖ ≤ C)
    (hfar : ∀ b > s, ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo s b, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ b > s, ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc s b ×ˢ closure d.conductor)) :
    ClassicalFaradayRealization (d.after s) := by
  classical
  let db := fun (t : ℝ) (x : E 3) => deriv (fun r => d.magneticField r x) (t+s)
  let wt := fun (t : ℝ) (y : E 5) => deriv (fun r => d.w r y) (t+s)
  have one (t : ℝ) (ht : 0 < t) : ∃ E : Field, HasGlobalCurl E (realizedField (db t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, E x = cross3 (d.physicalVelocity (t+s) x) (d.magneticField (t+s) x)-
        d.eta (t+s) (liftPhysical x) • d.conductorCurrent (t+s) x := by
    have hpos := add_pos ht hs₀
    obtain ⟨K,R,hK,H⟩ := hfar (t+s+1) (by linarith)
    exact scalar_global_faraday_from_periods d geo c P.domains.toMeridianVacuumCover hs hi hm hp hq vac hpos (law _ hpos)
      (hreg _ hpos) (hjoint _ hpos) (hw _ hpos) hK (H _ ⟨by linarith,by linarith⟩)
  let E (t : ℝ) : Field := if h : 0 < t then (one t h).choose else 0
  have good : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), HasGlobalCurl (E t) (realizedField (db t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, E t x = cross3 (d.physicalVelocity (t+s) x) (d.magneticField (t+s) x)-
        d.eta (t+s) (liftPhysical x) • d.conductorCurrent (t+s) x := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by simpa only [E,dite_eq_left (show 0 < t from ht)] using (one t ht).choose_spec)
  apply classical_realization_from_profiles (d.after s) geo ha hM hL (admissible_after hc hs₀.le)
    (fun t ht => hs _ (add_nonneg ht hs₀.le)) (fun t ht => htr _ (add_nonneg ht hs₀.le))
    (fun t ht => hm _ (add_nonneg ht hs₀.le)) (fun t ht => hdiv _ (add_nonneg ht hs₀.le))
    (fun t ht => hv _ (add_nonneg ht hs₀.le)) (fun t ht => hmatch _ (add_pos_of_nonneg_of_pos ht hs₀))
    (by change d.HasFiniteMagneticEnergy (0+s); simpa using hinit) (db := db) (wt := wt) _ _ _
    (good.mono (fun _ h => h.1)) (good.mono (fun _ h => h.2))
  · intro T hT
    have wall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
      simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
    filter_upwards [wall,radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx hρ
    have der (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun r => (d.after s).magneticField r x) (db t x) t := by
      have hpos := add_pos_of_nonneg_of_pos ht hs₀
      have hd := (poloidal_component_faraday d (hjoint _ hpos x hx)).differentiableAt.add
        (classical_toroidal_time_regular_from_amplitudes d geo c hi hm vac hpos (law _ hpos).differentiable hx hρ)
      change DifferentiableAt ℝ (fun r => d.magneticField r x) (t+s) at hd
      change HasDerivAt (fun r => d.magneticField (r+s) x) (db t x) t
      simpa only [db,Function.comp_def,one_smul] using hd.hasDerivAt.scomp t ((hasDerivAt_id' t).add_const s)
    exact ⟨fun t ht => (der t ht.1).continuousAt.continuousWithinAt,fun t ht => der t ht.1.le⟩
  · intro T hT
    obtain ⟨A,hA⟩ := ordinary_far_field geo c (fun j => (P.domains.cavity j).2.1)
    obtain ⟨K,R,hK,H⟩ := hfar (T+s) (by linarith)
    obtain ⟨C,HC⟩ := hnear (T+s) (by linarith) (max A R)
    refine ⟨C,K,max A R,hK,fun t ht => HC _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    intro t ht x hx
    have hpos := add_pos ht.1 hs₀
    obtain ⟨hxv,hxc⟩ := hA x (lt_of_le_of_lt (le_max_left ..) hx)
    refine ⟨?_,H _ ⟨by linarith [ht.1],by linarith [ht.2]⟩ x (lt_of_le_of_lt (le_max_right ..) hx)⟩
    have pol := poloidal_component_faraday d (hjoint _ hpos x (fun h => hxv (frontier_subset_closure h)))
    have tor := ordinary_toroidal_time_derivative d geo c vac hpos hxv hxc
    have both := pol.add tor
    change HasDerivAt (fun r => d.magneticField r x) _ (t+s) at both
    exact both.deriv.trans (by rw [add_zero,PhysicalData.poloidalElectric,curl_toroidal_reconstruction ((hw _ hpos).differentiable (by decide) _)])
  · intro T hT
    apply (hj (T+s) (by linarith)).comp (continuous_fst.add_const s |>.prodMk continuous_snd).continuousOn
    intro p hp'
    exact ⟨⟨by linarith [hp'.1.1],by linarith [hp'.1.2]⟩,hp'.2⟩

/-- The oriented physical cavity equations give the corresponding signed periods. -/
theorem PhysicalData.faraday_restart_from_scalar_equations (d : PhysicalData) (geo : Geometry d.conductor)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L)
    (hi : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (law : c.FaradayEquation d) (vac : c.VacuumToroidalValues d)
    (hmatch : ∀ t > (0:ℝ), MatchedC1 d.conductor (d.magneticField t))
    (hreg : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x))
    (hjoint : ∀ t > (0:ℝ), ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt
      (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ∀ t > (0:ℝ), ContDiff ℝ 1 (fun y => deriv (fun r => d.w r y) t))
    {s : ℝ} (hs₀ : 0 < s) (hinit : d.HasFiniteMagneticEnergy s)
    (hnear : ∀ b > s, ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun r => d.magneticField r x) t‖ ≤ C)
    (hfar : ∀ b > s, ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo s b, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ b > s, ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc s b ×ˢ closure d.conductor)) :
    ClassicalFaradayRealization (d.after s) :=
  d.faraday_restart_from_periods geo P.sections hs ha hM hL hc hi hm htr hdiv hv hp hq
    (fun t ht => P.orientedMeridianVacuum.faradayPeriods law ht (hs t ht.le).2.2.1
      (fun x hx => ⟨(hreg t ht x hx).1,(hreg t ht x hx).2.1⟩)) vac hmatch hreg hjoint hw hs₀ hinit hnear hfar hj

end Cowling
