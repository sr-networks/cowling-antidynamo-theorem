module

public import Cowling.ClassicalConductorCurl
public import Cowling.ClassicalVacuumAssembly

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Each index selects either a toroidal cavity or the rotation of a
positive half of a signed ordinary vacuum section. -/
def meridionalVacuumRegion (c : CavityFamily) {n : ℕ} (D : Fin n → Set (E 2)) :
    Fin c.count ⊕ Fin n → Set (E 3) :=
  Sum.elim (fun j => revolvedDomain (c.crossSection j)) (fun k => revolvedDomain (D k ∩ positiveMeridian))

/-- These geometric hypotheses describe the actual oriented off-axis cavity
boundaries and a bounded truncation of the other vacuum regions on each
compact set. The truncation allows the ordinary exterior to be unbounded. -/
structure OrientedMeridianVacuum (G : Set (E 3)) (c : CavityFamily) : Prop where
  cavity : ∀ j, IsOpen (c.crossSection j) ∧ Bornology.IsBounded (c.crossSection j) ∧
    IsConnected (c.crossSection j) ∧ SmoothBoundary (c.crossSection j)
  boundary : ∀ j, RepresentsCavityBoundary (c.crossSection j) (c.curve j)
  gap : ∀ j, ∃ δ > 0, ∀ p ∈ closure (c.crossSection j), δ ≤ p 0
  wall : ∀ j k u, u ∈ Icc (0:ℝ) 1 → let p := c.curve j k u
    p ∈ closure (c.crossSection j) ∧ meridianPhysical p ∈ closure G
  vacuum : ∀ j, revolvedDomain (c.crossSection j) ⊆ (closure G)ᶜ
  truncation : ∀ K : Set (E 2), IsCompact K → ∃ n : ℕ, ∃ D : Fin n → Set (E 2),
    (∀ k, IsOpen (D k) ∧ Bornology.IsBounded (D k) ∧ IsConnected (D k) ∧ SmoothBoundary (D k) ∧
      (∀ p, radiusReflection p ∈ D k ↔ p ∈ D k) ∧ revolvedDomain (D k ∩ positiveMeridian) ⊆ (closure G)ᶜ) ∧
    Pairwise (fun i j => Disjoint (meridionalVacuumRegion c D i) (meridionalVacuumRegion c D j)) ∧
    ∀ x ∉ closure G, physicalMeridian x ∈ K → 0 < physicalMeridian x 0 → ∃ i, x ∈ meridionalVacuumRegion c D i

/-- The open vacuum regions cover the support of every meridional test
and each active cavity has a strictly positive radial gap. -/
structure MeridianVacuumCover (G : Set (E 3)) (c : CavityFamily) : Prop where
  cavity : ∀ j, IsOpen (c.crossSection j) ∧ Bornology.IsBounded (c.crossSection j) ∧
    IsConnected (c.crossSection j) ∧ SmoothBoundary (c.crossSection j)
  gap : ∀ j, ∃ δ > 0, ∀ p ∈ closure (c.crossSection j), δ ≤ p 0
  vacuum : ∀ j, revolvedDomain (c.crossSection j) ⊆ (closure G)ᶜ
  truncation : ∀ K : Set (E 2), IsCompact K → ∃ n : ℕ, ∃ D : Fin n → Set (E 2),
    (∀ k, IsOpen (D k) ∧ Bornology.IsBounded (D k) ∧ IsConnected (D k) ∧ SmoothBoundary (D k) ∧
      (∀ p, radiusReflection p ∈ D k ↔ p ∈ D k) ∧ revolvedDomain (D k ∩ positiveMeridian) ⊆ (closure G)ᶜ) ∧
    Pairwise (fun i j => Disjoint (meridionalVacuumRegion c D i) (meridionalVacuumRegion c D j)) ∧
    ∀ x ∉ closure G, physicalMeridian x ∈ K → 0 < physicalMeridian x 0 → ∃ i, x ∈ meridionalVacuumRegion c D i

theorem OrientedMeridianVacuum.cover {G : Set (E 3)} {c : CavityFamily} (H : OrientedMeridianVacuum G c) : MeridianVacuumCover G c :=
  ⟨H.cavity,H.gap,H.vacuum,H.truncation⟩

/-- The circulation period pairs each physical conductor-side electric
trace with the rate of change of its own cavity amplitude. -/
structure CavityFaradayPeriods (d : PhysicalData) (c : CavityFamily) (t : ℝ) : Prop where
  capacities : c.FinitePositiveCapacities
  differentiable : ∀ j, DifferentiableAt ℝ (c.amplitude j) t
  period : ∀ j (e : E 2 → E 2), ContDiff ℝ 1 e → EqOn e (d.cavityWallElectric t) (meridianPhysical ⁻¹' closure d.conductor) →
    (∫ p in c.crossSection j, cavityPlanarCurl e p) = c.capacity j * deriv (c.amplitude j) t

/-- The signed curve law gives the required period for every smooth
extension of the physical electric trace. -/
theorem OrientedMeridianVacuum.faradayPeriods {d : PhysicalData} {c : CavityFamily}
    (H : OrientedMeridianVacuum d.conductor c) (law : c.FaradayEquation d) {t : ℝ} (ht : 0 < t)
    (rot : Axisymmetric5 (d.wInterior t)) (reg : ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x)) :
    CavityFaradayPeriods d c t := by
  refine ⟨law.1,fun j => (law.2 j t ht).1,?_⟩
  intro j e he match'
  obtain ⟨δ,hδ,gap⟩ := H.gap j
  have period := cavity_electric_period d c law ht j rot (fun k u hu => by
    obtain ⟨hc,hx⟩ := H.wall j k u hu
    have z := reg _ hx
    rw [meridian_physical_lift] at z
    exact ⟨(hδ.trans_le (gap _ hc)).ne',z.1.differentiableAt (by decide),z.2.differentiableAt (by decide)⟩)
  rw [((H.boundary j) e he).2]
  apply Eq.trans _ period.symm
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  rw [←physical_cavity_wall_line]
  unfold cavityLine
  rw [match' ((H.wall j i u hu).2)]

/-- A positive-radius point of open physical vacuum has its standard
meridional representative in the open lifted vacuum. -/
theorem meridional_point_in_vacuum (d : PhysicalData) (geo : Geometry d.conductor)
    {x : E 3} (hx : x ∉ closure d.conductor) :
    meridionalPoint (physicalMeridian x) ∉ closure d.conductor5 := by
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  have hm : MapsTo physicalSlice d.conductor5 d.conductor := fun _ h => h
  have hc : Continuous physicalSlice := by unfold physicalSlice rho5 rhoSquared5; fun_prop
  have hrot : MapsTo (rotate (-θ)) (closure d.conductor) (closure d.conductor) :=
    (show MapsTo (rotate (-θ)) d.conductor d.conductor from fun y hy => (geo.rotational _ _).mpr hy).closure
      (show Continuous (rotate (-θ)) by unfold rotate; fun_prop)
  intro h
  have hsec := hm.closure hc h
  have hcoord : physicalSlice (meridionalPoint (physicalMeridian x)) = meridianSection (rhoSquared3 x,x 2) := by
    rw [physicalSlice,rho5,physical_meridian_lift_radius,slice_radius]
    rfl
  rw [hcoord,hθ] at hsec
  exact hx ((rotate_inverse θ x) ▸ hrot hsec)

theorem ordinary_toroidal_time_derivative (d : PhysicalData) (geo : Geometry d.conductor)
    (c : CavityFamily) (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t) {x : E 3}
    (hx : x ∉ closure d.conductor) (hm : ∀ j, x ∉ revolvedDomain (c.crossSection j)) :
    HasDerivAt (fun s => d.toroidalField s x) 0 t := by
  have hz := physical_meridian_vacuum d x (meridional_point_in_vacuum d geo hx)
  apply (hasDerivAt_const t (0 : E 3)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s h
  have hq := (hv s (le_of_lt h) _ hz).2 (fun j hj => hm j (show physicalMeridian x ∈ c.crossSection j by rwa [←(physical_meridian_lift_coordinates x).1]))
  rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,hq,zero_smul]

/-- On an oriented meridional vacuum geometry the scalar conductor equation
and cavity circulation laws construct a single whole-space Faraday field
for the toroidal magnetic evolution at every positive time. Its value in
the conductor is the true meridional Ohm field. -/
theorem toroidal_faraday_from_periods (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hgeo : MeridianVacuumCover d.conductor c) (hs : d.AxisymmetricData)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (hq : d.ToroidalEquation)
    (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t) (periods : CavityFaradayPeriods d c t)
    (hreg : ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x)) :
    ∃ P H : Field, HasGlobalCurl P H ∧
      (∀ᵐ x ∂volume.restrict d.conductor, P x = d.toroidalElectric t x) ∧
      ∀ᵐ x ∂volume, HasDerivAt (fun s => d.toroidalField s x) (H x) t := by
  classical
  obtain ⟨e,he,hk,hR,hw,hphysical⟩ := compact_conductor_meridional_lift d geo hs ht.le hreg
  obtain ⟨n,D,hD,hsep,hcover⟩ := hgeo.truncation (tsupport e) hk
  let Ω := meridionalVacuumRegion c D
  let src : Fin c.count ⊕ Fin n → E 2 → ℝ :=
    Sum.elim (fun j p => deriv (c.amplitude j) t/p 0) (fun _ _ => 0)
  have hcor (i) : let f := fun p => src i p-cavityPlanarCurl e p
      ∃ P : Field, (∀ᵐ x ∂volume, x ∉ Ω i → P x = 0) ∧ MemLp ((Ω i).indicator (revolvedSource f)) 2 volume ∧
        HasGlobalCurl P (realizedField ((Ω i).indicator (revolvedSource f))) := by
    cases i with
    | inl j =>
      obtain ⟨δ,hδ,hgap⟩ := hgeo.gap j
      obtain ⟨ho,hb,hc,hsmooth⟩ := hgeo.cavity j
      exact off_axis_correction_from_period c periods.capacities j ho hb hc hsmooth hδ
        (fun p h => hgap p (subset_closure h)) he (periods.period j e he hw)
    | inr k =>
      obtain ⟨ho,hb,hc,hsmooth,href,_⟩ := hD k
      simpa only [src,Ω,meridionalVacuumRegion,Sum.elim_inr,zero_sub] using reflected_vacuum_curl_correction ho hb hc hsmooth href he hR
  obtain ⟨P,H,hcurl,hnone,hsome⟩ := assemble_meridional_curl Ω src hsep he hk hcor
  have hΩ (i) : Ω i ⊆ (closure d.conductor)ᶜ := by
    cases i with
    | inl j => exact hgeo.vacuum j
    | inr k => exact (hD k).2.2.2.2.2
  have haxis : ∀ᵐ x ∂volume, 0 < physicalMeridian x 0 :=
    radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)
  have hwall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  refine ⟨P,H,hcurl,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae (s := d.conductor) hnone,ae_restrict_of_ae (s := d.conductor) haxis,
      ae_restrict_mem geo.isOpen.measurableSet] with x hx hρ hg
    have hall (i) : x ∉ Ω i := fun h => hΩ i h (subset_closure hg)
    exact (hx hall).1.trans (hphysical x (subset_closure hg) hρ)
  · filter_upwards [hnone,ae_all_iff.mpr hsome,haxis,hwall] with x hnone hsome hρ hwall
    by_cases ball : ∃ i, x ∈ Ω i
    · obtain ⟨i,hi⟩ := ball
      have hvac := hΩ i hi
      rw [hsome i hi]
      cases i with
      | inl j =>
        exact revolved_cavity_magnetic_derivative d c hv ht (periods.differentiable j) hρ hi (meridional_point_in_vacuum d geo hvac)
      | inr k =>
        have hex (j) : x ∉ revolvedDomain (c.crossSection j) := fun h =>
          disjoint_left.mp (hsep (show (Sum.inl j : Fin c.count ⊕ Fin n) ≠ Sum.inr k by simp)) h hi
        have hz : revolvedSource (src (Sum.inr k)) x = 0 := by ext i; fin_cases i <;> simp [src,revolvedSource]
        rw [hz]
        exact ordinary_toroidal_time_derivative d geo c hv ht hvac hex
    · push Not at ball
      rw [(hnone ball).2]
      by_cases hg : x ∈ d.conductor
      · exact conductor_meridional_curl_source d geo hs hr hm hq ht
          (fun y hy f hf => ((hreg y (subset_closure hy)).2.2 f hf).differentiableAt (by decide)) hw hg hρ
      · have hvac : x ∉ closure d.conductor := fun h => hwall (geo.isOpen.frontier_eq.symm ▸ ⟨h,hg⟩)
        have hout : physicalMeridian x ∉ tsupport e := fun h => (hcover x hvac h hρ).elim (fun i hi => ball i hi)
        have hz : revolvedSource (cavityPlanarCurl e) x = 0 := by
          ext i
          fin_cases i <;> simp [revolvedSource,cavity_planar_curl_off_support hout]
        rw [hz]
        exact ordinary_toroidal_time_derivative d geo c hv ht hvac (fun j => ball (.inl j))

/-- Oriented cavity curves give the toroidal global Faraday law through their signed periods. -/
theorem toroidal_global_faraday (d : PhysicalData) (geo : Geometry d.conductor) (c : CavityFamily)
    (hgeo : OrientedMeridianVacuum d.conductor c) (hs : d.AxisymmetricData)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (hq : d.ToroidalEquation)
    (hlaw : c.FaradayEquation d) (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x)) :
    ∃ P H : Field, HasGlobalCurl P H ∧
      (∀ᵐ x ∂volume.restrict d.conductor, P x = d.toroidalElectric t x) ∧
      ∀ᵐ x ∂volume, HasDerivAt (fun s => d.toroidalField s x) (H x) t := by
  exact toroidal_faraday_from_periods d geo c hgeo.cover hs hr hm hq hv ht
    (hgeo.faradayPeriods hlaw ht (hs t ht.le).2.2.1 (fun x hx => ⟨(hreg x hx).1,(hreg x hx).2.1⟩)) hreg

end Cowling
