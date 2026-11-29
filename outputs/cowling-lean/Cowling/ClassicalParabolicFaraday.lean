module

public import Cowling.ClassicalScalarEnergyTrace
public import Cowling.ClassicalPotentialTesting
public import Cowling.ClassicalToroidalTrajectory

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A Faraday test may be integrated against its current on the conductor:
the current of the test vanishes throughout the open vacuum. -/
theorem graph_pair_on_conductor {G : Set (E 3)} (hm : MeasurableSet G) {F K electric : Field}
    (hg : CurlGraph G F K) {P : E 3 → E 3} (he : ∀ᵐ x ∂volume.restrict G, electric x = P x) :
    inner ℝ electric K = ∫ x in G, inner ℝ (P x) (K x) := by
  rw [L2.inner_def,←integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hm).mp he,(ae_restrict_iff' hm.compl).mp hg.vacuum] with x hi ho
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx,hi hx]
  · rw [indicator_of_notMem hx,ho hx,inner_zero_right]

/-- Every whole-space Faraday test differentiates the sum of the poloidal and
toroidal magnetic pairings. Its derivative is the physical conductor power.
The signed periods reconstruct the toroidal electric field in every cavity. -/
theorem PhysicalCavitySections.magnetic_pairing_from_scalar_equations {d : PhysicalData}
    {geo : Geometry d.conductor} {c : CavityFamily} (P : PhysicalCavitySections geo c)
    (symm : d.AxisymmetricData) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : c.VacuumToroidalValues d)
    (w : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (q : d.ToroidalPowerRegularity)
    (far : ∀ s > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w s (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w s) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    {t : ℝ} (ht : 0 < t) (periods : CavityFaradayPeriods d c t)
    (co : ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    {F K : Field} (hg : CurlGraph d.conductor F K) :
    HasDerivAt (fun r => inner ℝ (d.magneticTrajectory r) F)
      (∫ x in d.conductor, inner ℝ (cross3 (d.physicalVelocity t x) (d.magneticField t x) -
        d.eta t (liftPhysical x) • d.conductorCurrent t x) (K x)) t := by
  have ir := d.interior_regular_of_parabolic_profiles w q
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx =>
    (d.mem_lift_conductor geo x).mpr hx).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  obtain ⟨electric,H,curl,ohm,dt⟩ := toroidal_faraday_from_periods d geo c P.domains.toMeridianVacuumCover symm ir hm hq vac ht periods
    (fun x hx => ⟨(w t ht).spatial _ (lift hx),q.spatial t ht _ (lift hx),co _ (lift hx)⟩)
  have pol := d.poloidal_pairing_derivative geo hm htr (fun s hs y hy => ((w s hs).interior y hy).joint) far hg ht
  have hrep : H =ᵐ[volume] fun x => deriv (fun r => d.toroidalField r x) t := dt.mono (fun _ h => h.deriv.symm)
  have ident : realizedField (fun x => deriv (fun r => d.toroidalField r x) t) = H :=
    Lp.ext ((realizedField_rep ((Lp.memLp H).ae_eq hrep)).trans hrep.symm)
  have tor := P.toroidal_trajectory_derivative vac hm htr q ht
  rw [ident] at tor
  have torTest : HasDerivAt (fun s => inner ℝ (realizedField (d.toroidalField s)) F) (inner ℝ H F) t := by
    simpa using tor.inner ℝ (hasDerivAt_const t F)
  have addFields (s : ℝ) (hs : 0 < s) : d.magneticTrajectory s =
      realizedField (d.poloidalField s) + realizedField (d.toroidalField s) := by
    obtain ⟨C,R,hC,hfar⟩ := far s hs
    obtain ⟨_,ps,_⟩ := poloidal_potential_curl geo (htr s hs.le).1 hC hfar
    have ts := P.toroidal_field_memLp vac htr hs.le
    have both : MemLp (d.magneticField s) 2 volume := ps.add ts
    apply Lp.ext
    filter_upwards [realizedField_rep both,realizedField_rep ps,realizedField_rep ts,
      Lp.coeFn_add (realizedField (d.poloidalField s)) (realizedField (d.toroidalField s))] with x hab hp' ht' add'
    exact hab.trans ((congrArg₂ (·+·) hp'.symm ht'.symm).trans add'.symm)
  apply ((pol.add torTest).congr_of_eventuallyEq ?_).congr_deriv
  · rw [global_curl_graph_pair curl hg,graph_pair_on_conductor geo.isOpen.measurableSet hg ohm]
    have eta (x : E 3) (hx : x ∈ d.conductor) := conductor_electric_reconstruction d geo symm ir hm hp ht hx
    have htor : IntegrableOn (fun x => inner ℝ (d.toroidalElectric t x) (K x)) d.conductor :=
      (L2.integrable_inner (𝕜 := ℝ) electric K).integrableOn.congr (ohm.mono (fun x h => congrArg (fun v => inner ℝ v (K x)) h))
    have hpol : IntegrableOn (fun x => inner ℝ (d.poloidalElectric t x) (K x)) d.conductor := by
      let A (x : E 3) := (fderiv ℝ (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,liftPhysical x) (1,0)) • rotationGenerator x
      have cont : ContinuousOn A (closure d.conductor) := by
        intro x hx
        have jet := ((((w t ht).interior _ (lift hx)).joint.fderiv_right (m := 0) (by decide)).continuousAt).clm_apply (continuousAt_const (y := ((1:ℝ),(0:E 5))))
        exact ((jet.comp (f := fun x : E 3 => (t,liftPhysical x))
          (continuousAt_const.prodMk (physicalLiftLinear.continuous.congr physicalLiftLinear_apply).continuousAt)).smul
          rotation_generator_smooth.continuous.continuousAt).continuousWithinAt
      have val (x : E 3) (hx : x ∈ d.conductor) : d.poloidalElectric t x = A x := by
        have eq : (fun r => d.w r (liftPhysical x)) =ᶠ[𝓝 t] fun r => d.wInterior r (liftPhysical x) := by
          filter_upwards [Ioi_mem_nhds ht] with r hr using (hm r hr.le _ (lift (subset_closure hx))).1.symm
        have sl := time_slice_jet ((w t ht).interior _ (lift (subset_closure hx))).joint.differentiableAt_one
        rw [PhysicalData.poloidalElectric,toroidal_reconstruction_generator,eq.deriv_eq,sl.deriv]
      obtain ⟨N,hN⟩ := geo.bounded.isCompact_closure.exists_bound_of_continuousOn cont
      let : IsFiniteMeasure (volume.restrict d.conductor) := isFiniteMeasure_restrict.mpr geo.bounded.measure_lt_top.ne
      have hK := ((Lp.memLp K).restrict d.conductor).integrable (by norm_num)
      apply Integrable.congr _ (ae_restrict_of_forall_mem geo.isOpen.measurableSet (fun x hx => congrArg (fun v => inner ℝ v (K x)) (val x hx).symm))
      apply (hK.norm.const_mul N).mono' (((cont.mono subset_closure).aestronglyMeasurable geo.isOpen.measurableSet).inner
        (Lp.stronglyMeasurable K).aestronglyMeasurable)
      exact ae_restrict_of_forall_mem geo.isOpen.measurableSet (fun x hx => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hN x (subset_closure hx)) (norm_nonneg _)))
    rw [←integral_add hpol htor]
    exact setIntegral_congr_fun geo.isOpen.measurableSet (fun x hx => by simp only [←inner_add_left,eta x hx])
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [addFields s hs,inner_add_left,Pi.add_apply]

/-- The scalar Faraday pairings at positive times construct a whole-space weak
solution on every positive restart. The magnetic field only needs continuity
in its energy norm. -/
theorem PhysicalData.faraday_restart_from_scalar_pairings (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hc : Admissible d.conductor d.weakCoefficients a M L)
    (symm : d.AxisymmetricData) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (matched : ∀ t > (0:ℝ), MatchedC1 d.conductor (d.magneticField t))
    (bc : ContinuousOn d.magneticTrajectory (Ici 0)) (rep : ∀ t ≥ (0:ℝ), d.magneticTrajectory t =ᵐ[volume] d.magneticField t)
    (jc : ∀ l > (0:ℝ), ∀ u : ℝ, ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc l u ×ˢ closure d.conductor))
    (pair : ∀ t > (0:ℝ), ∀ F K : Field, CurlGraph d.conductor F K →
      HasDerivAt (fun r => inner ℝ (d.magneticTrajectory r) F)
        (∫ x in d.conductor, inner ℝ (cross3 (d.physicalVelocity t x) (d.magneticField t x) -
          d.eta t (liftPhysical x) • d.conductorCurrent t x) (K x)) t)
    {s : ℝ} (hs : 0 < s) : ClassicalFaradayRealization (d.after s) := by
  let D := d.after s
  have pos (r : ℝ) (hr : 0 ≤ r) := add_pos_of_nonneg_of_pos hr hs
  have hb (r : ℝ) (hr : 0 ≤ r) : D.magneticTrajectory r =ᵐ[volume] D.magneticField r := rep (r+s) (pos r hr).le
  have jslab (T : ℝ) : ContinuousOn (fun p : ℝ × E 3 => D.conductorCurrent p.1 p.2) (Icc 0 T ×ˢ closure d.conductor) := by
    apply (jc s hs (T+s)).comp ((continuous_fst.add_const s).prodMk continuous_snd).continuousOn
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩
  have hj (r : ℝ) (hr : 0 ≤ r) : D.currentTrajectory r =ᵐ[volume] d.conductor.indicator (D.conductorCurrent r) :=
    (classical_current_slab geo (jslab (r+1))).1 r ⟨hr,by linarith⟩
  have graph (r : ℝ) (hr : 0 ≤ r) : CurlGraph d.conductor (D.magneticTrajectory r) (D.currentTrajectory r) := by
    have hi := (d.interior_field_and_current geo hm (pos r hr).le).2
    apply matched_magnetic_graph geo (matched (r+s) (pos r hr)) (hb r hr) _ (hdiv _ (pos r hr).le) (hv _ (pos r hr).le)
    apply (hj r hr).trans (ae_of_all _ ?_)
    intro x
    by_cases hx : x ∈ d.conductor
    · simp only [indicator_of_mem hx]; exact hi hx
    · simp [hx]
  have deriv (F K : Field) (hg : CurlGraph d.conductor F K) (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun u => inner ℝ (D.magneticTrajectory u) F)
        (emfPair d.conductor D.weakCoefficients D.magneticTrajectory D.currentTrajectory K r) r := by
    have raw := pair (r+s) (pos r hr.le) F K hg
    have shifted := raw.comp r ((hasDerivAt_id' r).add_const s)
    rw [mul_one] at shifted
    apply shifted.congr_deriv
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := d.conductor) (hb r hr.le),ae_restrict_of_ae (s := d.conductor) (hj r hr.le),
      ae_restrict_mem geo.isOpen.measurableSet] with x h₁ h₂ hx
    rw [indicator_of_mem hx] at h₂
    exact congrArg (fun z => inner ℝ z (K x)) (congrArg₂ (·-·)
      (congrArg (cross3 (d.physicalVelocity (r+s) x)) h₁.symm)
      (congrArg (fun z => d.eta (r+s) (liftPhysical x) • z) h₂.symm))
  refine ⟨?_,?_,hb,hj⟩
  · apply solution_of_scalar_faraday_pairings geo ha hM hL (admissible_after hc hs.le)
      (bc.comp (continuous_id.add_const s).continuousOn (fun r hr => (pos r hr).le))
      (fun T _ => (classical_current_slab geo (jslab T)).2) (ae_restrict_of_forall_mem measurableSet_Ici graph)
      (fun F K g r hr => (deriv F K g r hr).differentiableAt)
    intro F K g
    rw [←restrict_Ioi_eq_restrict_Ici]
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => (deriv F K g r hr).deriv)
  · intro θ
    have eq := hb 0 le_rfl
    filter_upwards [((axialRotation_preserves_volume θ).quasiMeasurePreserving.ae_eq_comp eq),eq] with x h₁ h₂
    exact h₁.trans ((classical_field_rotates d (symm (0+s) (pos 0 le_rfl).le).1
      (symm (0+s) (pos 0 le_rfl).le).2.1 ((htr (0+s) (pos 0 le_rfl).le).1.differentiable (by decide)) θ x).trans
      (congrArg (rotate θ) h₂.symm))

end Cowling
