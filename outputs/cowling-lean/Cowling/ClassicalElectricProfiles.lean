module

public import Cowling.ClassicalWallCurl

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A classical electric profile with one-sided continuous traces and an
inverse-square exterior bound gives a physical whole-space energy field. -/
theorem electric_profile_memLp {G : Set (E 3)} (geo : Geometry G) {f g : E 3 → E 3}
    (hf : ContinuousOn f (closure G)) (hg : ContinuousOn g Gᶜ) {K R : ℝ} (hK : 0 ≤ K)
    (hfar : ∀ x ∈ Gᶜ, R < ‖x‖ → ‖g x‖ ≤ K/(1+‖x‖)^2) : MemLp (G.piecewise f g) 2 volume := by
  obtain ⟨R₀,_,hR₀⟩ := geo.bounded.exists_pos_norm_le
  let A := closedBall (0 : E 3) (max R₀ R)
  have hA : IsCompact A := isCompact_closedBall ..
  obtain ⟨C,hC⟩ := geo.bounded.isCompact_closure.exists_bound_of_continuousOn hf
  obtain ⟨C',hC'⟩ := (hA.inter_right geo.isOpen.isClosed_compl).exists_bound_of_continuousOn
    (hg.mono (inter_subset_right (s := A)))
  let V := A.indicator (fun _ => max C C')
  let W := fun x : E 3 => K*((1+‖x‖)^2)⁻¹
  have hV : MemLp V 2 volume := memLp_indicator_const 2 hA.measurableSet.nullMeasurableSet _
    (.inr hA.measure_lt_top.ne)
  have hW : MemLp W 2 volume := (exterior_power_memLp 2 (by decide)).const_mul K
  apply (hV.add hW).mono' (((hf.mono subset_closure).measurable_piecewise hg geo.isOpen.measurableSet).aestronglyMeasurable)
  filter_upwards with x
  by_cases hx : x ∈ A
  · have hbound : ‖G.piecewise f g x‖ ≤ max C C' := by
      by_cases h : x ∈ G
      · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC _ (subset_closure h)).trans (le_max_left ..)
      · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' _ ⟨hx,h⟩).trans (le_max_right ..)
    change ‖G.piecewise f g x‖ ≤ A.indicator _ x+W x
    rw [indicator_of_mem hx]
    exact hbound.trans (le_add_of_nonneg_right (mul_nonneg hK (by positivity)))
  · have hr : max R₀ R < ‖x‖ := by simpa [A,mem_closedBall,dist_zero_right] using hx
    have hg' : x ∉ G := fun h => ((le_max_left R₀ R).trans_lt hr).not_ge (hR₀ _ h)
    change ‖G.piecewise f g x‖ ≤ A.indicator _ x+W x
    rw [piecewise_eq_of_notMem _ _ _ hg',indicator_of_notMem hx,zero_add]
    simpa only [W,div_eq_mul_inv] using hfar x hg' ((le_max_right R₀ R).trans_lt hr)

/-- The azimuthal potential for the time derivative of the poloidal magnetic
field has the usual inverse-square electric bound in the unbounded vacuum. -/
theorem electric_poloidal_far_field {w : E 5 → ℝ} {x : E 3} {K : ℝ} (hK : 0 ≤ K)
    (hw : |w (liftPhysical x)| ≤ K/(1+‖x‖)^3) :
    ‖PhysicalData.toroidalFrom w x‖ ≤ 2*K/(1+‖x‖)^2 := by
  have hb := physical_norm_le_components (PhysicalData.toroidalFrom w x)
  change ‖PhysicalData.toroidalFrom w x‖ ≤ |-(x 1)*w (liftPhysical x)|+|x 0*w (liftPhysical x)|+|0| at hb
  simp only [neg_mul,abs_neg,abs_mul,abs_zero,add_zero] at hb
  have h (i : Fin 3) := mul_le_mul (PiLp.norm_apply_le x i) hw (abs_nonneg _) (norm_nonneg x)
  simp only [Real.norm_eq_abs] at h
  have hpow : 2*(‖x‖*(K/(1+‖x‖)^3)) ≤ 2*K/(1+‖x‖)^2 := by
    field_simp
    linarith only [hK]
  exact (by linarith only [hb,h 0,h 1] : ‖PhysicalData.toroidalFrom w x‖ ≤ 2*(‖x‖*(K/(1+‖x‖)^3))).trans hpow

/-- These physical data specify the one-sided negative electric fields at a
fixed time. Faraday's equation uses ordinary curls in both open regions.
Tangential matching applies on the entire interface, including cavity walls. -/
structure ClassicalElectricTraces (d : PhysicalData) (t : ℝ) (db f g : E 3 → E 3) : Prop where
  conductorRegular : ∀ x ∈ closure d.conductor, ContDiffAt ℝ 1 f x
  vacuumRegular : ∀ x ∈ d.conductorᶜ, ContDiffAt ℝ 1 g x
  jumpRegular : ∀ x ∈ frontier d.conductor, ContDiffAt ℝ 2 (fun y => f y-g y) x
  tangential : TangentialWallJump d.conductor (fun y => f y-g y)
  conductorCurl : ∀ x ∈ d.conductor, db x = curl3 f x
  vacuumCurl : ∀ x ∉ closure d.conductor, db x = curl3 g x
  ohm : ∀ x ∈ d.conductor, f x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
    d.eta t (liftPhysical x) • d.conductorCurrent t x
  exteriorDecay : ∃ K R : ℝ, 0 ≤ K ∧ ∀ x ∈ d.conductorᶜ, R < ‖x‖ → ‖g x‖ ≤ K/(1+‖x‖)^2

/-- The classical electric profiles determine an energy-space Faraday field
whose whole-space curl represents the magnetic time derivative. -/
theorem ClassicalElectricTraces.realization {d : PhysicalData} (geo : Geometry d.conductor) {t : ℝ}
    {db f g : E 3 → E 3} (h : ClassicalElectricTraces d t db f g) (hd : MemLp db 2 volume) :
    let P := realizedField (d.conductor.piecewise f g)
    HasGlobalCurl P (realizedField db) ∧ ∀ᵐ x ∂volume.restrict d.conductor,
      P x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-d.eta t (liftPhysical x) • d.conductorCurrent t x := by
  obtain ⟨K,R,hK,htail⟩ := h.exteriorDecay
  have hP := realizedField_rep (electric_profile_memLp geo
    (fun x hx => (h.conductorRegular x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h.vacuumRegular x hx).continuousAt.continuousWithinAt) hK htail)
  have hwall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  constructor
  · apply global_curl_of_tangential_traces geo h.conductorRegular h.vacuumRegular h.jumpRegular h.tangential hP
    filter_upwards [hwall,realizedField_rep hd] with x hx hrep
    rw [geo.isOpen.frontier_eq] at hx
    by_cases hin : x ∈ d.conductor
    · exact hrep.trans ((h.conductorCurl x hin).trans (piecewise_eq_of_mem _ _ _ hin).symm)
    · have hext : x ∉ closure d.conductor := fun hc => hx ⟨hc,hin⟩
      exact hrep.trans ((h.vacuumCurl x hext).trans (piecewise_eq_of_notMem _ _ _ hin).symm)
  · filter_upwards [ae_restrict_of_ae (s := d.conductor) hP,ae_restrict_mem geo.isOpen.measurableSet] with x hp hx
    exact hp.trans ((piecewise_eq_of_mem _ _ _ hx).trans (h.ohm x hx))


/-- The energy decay theorem follows from classical one-sided Maxwell equations,
tangential electric matching and Ohm's law. Both Hilbert-space trajectories and
the global Faraday test identity are obtained from the physical profiles. -/
theorem classical_energy_of_electric_traces (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L) (hs : d.AxisymmetricData)
    (htr : d.TransmissionRegularity) (hagree : d.InteriorExtensionsAgree)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hm : ∀ t ≥ (0:ℝ), MatchedC1 d.conductor (d.magneticField t)) (h₀ : d.HasFiniteMagneticEnergy 0)
    {db : ℝ → E 3 → E 3} {wt : ℝ → E 5 → ℝ}
    (htime : ∀ T > (0:ℝ), ∀ᵐ x ∂volume, ContinuousOn (fun t => d.magneticField t x) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => d.magneticField s x) (db t x) t)
    (hext : ∀ T > (0:ℝ), ∃ C K R : ℝ, 0 ≤ K ∧
      (∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R → ‖db t x‖ ≤ C) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ → db t x = PhysicalData.poloidalFrom (wt t) x ∧
        |wt t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (wt t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2)
      (Icc 0 T ×ˢ closure d.conductor))
    (helectric : ∀ t > (0:ℝ), ∃ f g, ClassicalElectricTraces d t (db t) f g) : EnergyConclusion d := by
  classical
  have one (t : ℝ) (ht : 0 < t) : ∃ P : Field, HasGlobalCurl P (realizedField (db t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, P x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
        d.eta t (liftPhysical x) • d.conductorCurrent t x := by
    obtain ⟨f,g,h⟩ := helectric t ht
    have hT : 0 < t+1 := by linarith
    have htT : t ∈ Ioo 0 (t+1) := ⟨ht,by linarith⟩
    obtain ⟨C,K,R,hK,hnear,hfar⟩ := hext (t+1) hT
    obtain ⟨U,hU,hu⟩ := exterior_poloidal_envelope hK hnear hfar
    have hmeas := time_derivative_spatially_measurable ht
      (fun s hs => ((hm s hs).locallyLipschitz geo.isOpen).continuous.aestronglyMeasurable)
      ((htime (t+1) hT).mono (fun x hx => hx.2 t htT))
    exact ⟨_,h.realization geo (hU.mono' hmeas (ae_of_all _ (hu t htT)))⟩
  let P (t : ℝ) : Field := if h : 0 < t then (one t h).choose else 0
  have good : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), HasGlobalCurl (P t) (realizedField (db t)) ∧
      ∀ᵐ x ∂volume.restrict d.conductor, P t x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
        d.eta t (liftPhysical x) • d.conductorCurrent t x := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    simpa only [P,dite_eq_left (show 0 < t from ht)] using (one t ht).choose_spec
  exact classical_energy_from_profiles d geo ha hM hL hc hs htr hagree hdiv hv hm h₀ htime hext hj
    (good.mono (fun _ h => h.1)) (good.mono (fun _ h => h.2))

end Cowling
