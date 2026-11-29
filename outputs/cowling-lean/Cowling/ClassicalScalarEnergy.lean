module

public import Cowling.ClassicalGeometricVacuum
public import Cowling.ClassicalLiftedVolume

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical radius and height determine the distance from the origin. -/
theorem physical_meridian_norm (x : E 3) : ‖physicalMeridian x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three,physicalMeridian,radiusHeight,
    rhoSquared3,add_assoc]
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  ring

/-- One physical ball contains the conductor and all active toroidal cavities. -/
theorem ordinary_far_field {G : Set (E 3)} (geo : Geometry G) (c : CavityFamily)
    (hb : ∀ j, Bornology.IsBounded (c.crossSection j)) :
    ∃ R : ℝ, ∀ x : E 3, R < ‖x‖ → x ∉ closure G ∧ ∀ j, x ∉ revolvedDomain (c.crossSection j) := by
  obtain ⟨A,_,hA⟩ := geo.bounded.closure.exists_pos_norm_le
  obtain ⟨B,_,hB⟩ := (Bornology.isBounded_iUnion.mpr hb).exists_pos_norm_le
  refine ⟨max A B,fun x hx => ⟨fun h => (lt_of_le_of_lt (le_max_left ..) hx).not_ge (hA _ h),?_⟩⟩
  intro j hj
  have h := hB _ (mem_iUnion.mpr ⟨j,hj⟩)
  rw [physical_meridian_norm] at h
  exact (lt_of_le_of_lt (le_max_right ..) hx).not_ge h

theorem classical_toroidal_time_regular_from_amplitudes (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (hv : c.VacuumToroidalValues d)
    {t : ℝ} (ht : 0 < t) (ham : ∀ j, DifferentiableAt ℝ (c.amplitude j) t) {x : E 3}
    (hf : x ∉ frontier d.conductor) (hρ : 0 < physicalMeridian x 0) :
    DifferentiableAt ℝ (fun s => d.toroidalField s x) t := by
  by_cases hg : x ∈ d.conductor
  · let y := liftPhysical x
    have hy := (d.mem_lift_conductor geo x).mpr hg
    apply (((hr t ht).2.2.2 y hy).hasDerivAt.smul_const (rotationGenerator x)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s h
    rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,(hm s (le_of_lt h) y (subset_closure hy)).2]
  · have hx : x ∉ closure d.conductor := fun h => hf (geo.isOpen.frontier_eq.symm ▸ ⟨h,hg⟩)
    by_cases he : ∃ j, x ∈ revolvedDomain (c.crossSection j)
    · obtain ⟨j,hj⟩ := he
      exact (revolved_cavity_magnetic_derivative d c hv ht (ham j) hρ hj
        (meridional_point_in_vacuum d geo hx)).differentiableAt
    · exact (ordinary_toroidal_time_derivative d geo c hv ht hx (not_exists.mp he)).differentiableAt

/-- The oriented physical cavity equations give the corresponding signed periods. -/
theorem classical_toroidal_time_regular (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (hv : c.VacuumToroidalValues d)
    (hlaw : c.FaradayEquation d) {t : ℝ} (ht : 0 < t) {x : E 3}
    (hf : x ∉ frontier d.conductor) (hρ : 0 < physicalMeridian x 0) :
    DifferentiableAt ℝ (fun s => d.toroidalField s x) t :=
  classical_toroidal_time_regular_from_amplitudes d geo c hr hm hv ht (fun j => (hlaw.2 j t ht).1) hf hρ

/-- The scalar equations and oriented cavity laws imply the whole-space
Faraday identity with the physical Ohm field in the conductor. The electric
field in vacuum is constructed as an energy field at each positive time. -/
theorem scalar_global_faraday_from_periods (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hg : MeridianVacuumCover d.conductor c) (hs : d.AxisymmetricData)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation)
    (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t) (periods : CavityFaradayPeriods d c t)
    (hreg : ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x))
    (hjoint : ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t)) {K R : ℝ} (hK : 0 ≤ K)
    (hfar : ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ∃ P : Field, HasGlobalCurl P (realizedField (fun x => deriv (fun s => d.magneticField s x) t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, P x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
        d.eta t (liftPhysical x) • d.conductorCurrent t x := by
  let P₁ := realizedField (d.poloidalElectric t)
  let H₁ := realizedField (fun x => deriv (fun s => d.poloidalField s x) t)
  obtain ⟨he,hd,h₁⟩ := poloidal_global_faraday_fields d geo hjoint hw hK hfar
  obtain ⟨P₂,H₂,h₂,hohm,htime⟩ := toroidal_faraday_from_periods d geo c hg hs hr hm hq hv ht periods hreg
  have hwall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have hrep : (H₁+H₂ : Field) =ᵐ[volume] fun x => deriv (fun s => d.magneticField s x) t := by
    filter_upwards [Lp.coeFn_add H₁ H₂,realizedField_rep hd,htime,hwall] with x hsum h hx hwall
    have hpol := poloidal_component_faraday d (hjoint x hwall)
    have hfull := hpol.add hx
    change HasDerivAt (fun s => d.magneticField s x) _ t at hfull
    exact hsum.trans ((congrArg (·+H₂ x) (h.trans hpol.deriv)).trans hfull.deriv.symm)
  have heq : H₁+H₂ = realizedField (fun x => deriv (fun s => d.magneticField s x) t) :=
    Lp.ext (hrep.trans (realizedField_rep ((Lp.memLp _).ae_eq hrep)).symm)
  refine ⟨P₁+P₂,?_,?_⟩
  · rw [←heq,global_curl_test_inner]
    intro v
    simp only [inner_add_left]
    exact congrArg₂ (·+·) (global_curl_test_inner.mp h₁ v) (global_curl_test_inner.mp h₂ v)
  · filter_upwards [ae_restrict_of_ae (s := d.conductor) (Lp.coeFn_add P₁ P₂),
      ae_restrict_of_ae (s := d.conductor) (realizedField_rep he),hohm,ae_restrict_mem geo.isOpen.measurableSet] with x hh he ho hx
    exact hh.trans ((congrArg₂ (·+·) he ho).trans (conductor_electric_reconstruction d geo hs hr hm hp ht hx).symm)

/-- The oriented physical cavity equations give the corresponding signed periods. -/
theorem scalar_global_faraday (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hg : OrientedMeridianVacuum d.conductor c) (hs : d.AxisymmetricData)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (hlaw : c.FaradayEquation d)
    (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x))
    (hjoint : ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t)) {K R : ℝ} (hK : 0 ≤ K)
    (hfar : ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    ∃ P : Field, HasGlobalCurl P (realizedField (fun x => deriv (fun s => d.magneticField s x) t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, P x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
        d.eta t (liftPhysical x) • d.conductorCurrent t x :=
  scalar_global_faraday_from_periods d geo c hg.cover hs hr hm hp hq hv ht
    (hg.faradayPeriods hlaw ht (hs t ht.le).2.2.1 (fun x hx => ⟨(hreg x hx).1,(hreg x hx).2.1⟩)) hreg hjoint hw hK hfar

section

variable (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hg : OrientedMeridianVacuum d.conductor c) (P : PhysicalCavityParametrization geo c)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L) (hs : d.AxisymmetricData)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (hlaw : c.FaradayEquation d) (hcav : c.VacuumToroidalValues d)
    (hmatch : ∀ t ≥ (0:ℝ), MatchedC1 d.conductor (d.magneticField t)) (h₀ : d.HasFiniteMagneticEnergy 0)
    (hini : ∀ᵐ x ∂volume, ContinuousWithinAt (fun t => d.magneticField t x) (Ici 0) 0)
    (hreg : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x))
    (hjoint : ∀ t > (0:ℝ), ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ∀ t > (0:ℝ), ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    (hnear : ∀ T > (0:ℝ), ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun s => d.magneticField s x) t‖ ≤ C)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc 0 T ×ˢ closure d.conductor))

include geo ha hM hL hc hs hr hm htr hdiv hv hp hq hlaw hcav hmatch h₀ hini hreg hjoint hw hnear hfar hj

include hg in
/-- The scalar transmission and cavity equations produce the classical field
and conductor current as a global variational solution. -/
theorem classical_realization_from_scalar_equations : ClassicalFaradayRealization d := by
  classical
  let db (t : ℝ) (x : E 3) := deriv (fun s => d.magneticField s x) t
  let wt (t : ℝ) (y : E 5) := deriv (fun s => d.w s y) t
  have one (t : ℝ) (ht : 0 < t) : ∃ P : Field, HasGlobalCurl P (realizedField (db t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, P x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
        d.eta t (liftPhysical x) • d.conductorCurrent t x := by
    obtain ⟨K,R,hK,h⟩ := hfar (t+1) (by linarith)
    exact scalar_global_faraday d geo c hg hs hr hm hp hq hlaw hcav ht (hreg t ht) (hjoint t ht) (hw t ht)
      hK (h t ⟨ht,by linarith⟩)
  let P (t : ℝ) : Field := if h : 0 < t then (one t h).choose else 0
  have good : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), HasGlobalCurl (P t) (realizedField (db t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, P t x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
        d.eta t (liftPhysical x) • d.conductorCurrent t x := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    simpa only [P,dite_eq_left (show 0 < t from ht)] using (one t ht).choose_spec
  apply classical_realization_from_profiles d geo ha hM hL hc hs htr hm hdiv hv hmatch h₀
    (db := db) (wt := wt) _ _ hj (good.mono (fun _ h => h.1)) (good.mono (fun _ h => h.2))
  · intro T hT
    have hwall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
      simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
    filter_upwards [hini,hwall,radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hstart hx hρ
    have hdiff (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (fun s => d.magneticField s x) t :=
      (poloidal_component_faraday d (hjoint t ht x hx)).differentiableAt.add
        (classical_toroidal_time_regular d geo c hr hm hcav hlaw ht hx hρ)
    refine ⟨?_,fun t ht => (hdiff t ht.1).hasDerivAt⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl|h
    · exact hstart.mono (fun _ z => z.1)
    · exact (hdiff _ h).continuousAt.continuousWithinAt
  · intro T hT
    obtain ⟨A,hA⟩ := ordinary_far_field geo c (fun j => (hg.cavity j).2.1)
    obtain ⟨K,R,hK,hF⟩ := hfar T hT
    obtain ⟨C,hC⟩ := hnear T hT (max A R)
    refine ⟨C,K,max A R,hK,hC,?_⟩
    intro t ht x hx
    obtain ⟨hxv,hxc⟩ := hA x (lt_of_le_of_lt (le_max_left ..) hx)
    refine ⟨?_,hF t ht x (lt_of_le_of_lt (le_max_right ..) hx)⟩
    have hpol := poloidal_component_faraday d (hjoint t ht.1 x (fun h => hxv (frontier_subset_closure h)))
    have htor := ordinary_toroidal_time_derivative d geo c hcav ht.1 hxv hxc
    have htot := hpol.add htor
    change HasDerivAt (fun s => d.magneticField s x) _ t at htot
    exact htot.deriv.trans (by rw [add_zero,PhysicalData.poloidalElectric,curl_toroidal_reconstruction ((hw t ht.1).differentiable (by decide) _)])

include hg in
/-- The scalar transmission problem on an oriented meridional geometry has
exponential whole-space magnetic energy decay under the stated classical
regularity, compact-slab bounds and exterior harmonic estimates. -/
theorem classical_energy_from_scalar_equations : EnergyConclusion d :=
  (classical_realization_from_scalar_equations d geo c hg ha hM hL hc hs hr hm htr hdiv hv hp hq hlaw
    hcav hmatch h₀ hini hreg hjoint hw hnear hfar hj).energy geo ha hM hL hc

include P in
/-- On the physical conductor, the scalar equations give exponential decay of both
whole-space magnetic energy and the lifted poloidal current integrated over
every unit time interval. The actual vacuum components determine all meridional
sections, including the truncations of the unbounded exterior. -/
theorem classical_decay_from_physical_cavities :
    EnergyConclusion d ∧ ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ C*Real.exp (-σ*s)*d.magneticEnergy 0 := by
  have h := classical_realization_from_scalar_equations d geo c P.orientedMeridianVacuum ha hM hL hc
    hs hr hm htr hdiv hv hp hq hlaw hcav hmatch h₀ hini hreg hjoint hw hnear hfar hj
  exact ⟨h.energy geo ha hM hL hc,h.lifted_current_decay geo ha hM hL hc hs
    (fun t ht x hx => (hreg t ht x hx).1)
    (fun t ht x hx => (hreg t ht x (subset_closure hx)).2.1.differentiableAt (by decide))⟩

end

end Cowling
