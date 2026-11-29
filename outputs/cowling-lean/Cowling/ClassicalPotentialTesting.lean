module

public import Cowling.ClassicalSlabRegularity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A graph test pairs the whole poloidal field with its test current through
a conductor integral of the potential. This identity only uses spatial derivatives. -/
theorem poloidal_potential_test {G : Set (E 3)} (geo : Geometry G)
    {w : E 5 → ℝ} (hw : ContDiff ℝ 1 w) {K R : ℝ} (hK : 0 ≤ K)
    (far : ∀ x : E 3, R < ‖x‖ → |w (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient w (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    {F J : Field} (graph : CurlGraph G F J) :
    inner ℝ (realizedField (PhysicalData.poloidalFrom w)) F = ∫ x in G, inner ℝ (PhysicalData.toroidalFrom w x) (J x) := by
  obtain ⟨hA,_,curl⟩ := poloidal_potential_curl geo hw hK far
  rw [global_curl_graph_pair curl graph,L2.inner_def,← integral_indicator geo.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [realizedField_rep hA,(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp graph.vacuum] with x h hJ
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx,h]
  · rw [indicator_of_notMem hx,hJ hx,inner_zero_right]

/-- The derivative of the potential paired with a square-integrable test current
can be taken on the bounded conductor. Only first joint derivatives are needed. -/
theorem conductor_potential_integral_derivative {G : Set (E 3)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {A : ℝ × E 3 → E 3} {a t b : ℝ} (ha : a < t) (hb' : t < b)
    (hc : ∀ s ∈ Icc a b, ∀ x ∈ closure G, ContDiffAt ℝ 1 A (s,x)) (J : Field) :
    HasDerivAt (fun s => ∫ x in G, inner ℝ (A (s,x)) (J x))
      (∫ x in G, inner ℝ (fderiv ℝ A (t,x) (1,0)) (J x)) t := by
  let I := Icc a b
  let S := I ×ˢ closure G
  let D (p : ℝ × E 3) := fderiv ℝ A p (1,0)
  have value : ContinuousOn A S := fun p hp => (hc _ hp.1 _ hp.2).continuousAt.continuousWithinAt
  have jet : ContinuousOn D S := fun p hp =>
    ((((hc _ hp.1 _ hp.2).fderiv_right (m := 0) (by decide)).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have comp := (isCompact_Icc (a := a) (b := b)).prod hb.isCompact_closure
  obtain ⟨M,hM⟩ := comp.exists_bound_of_continuousOn jet
  obtain ⟨N,hN⟩ := comp.exists_bound_of_continuousOn value
  have hI : I ∈ 𝓝 t := Icc_mem_nhds ha hb'
  have ht : t ∈ I := ⟨ha.le,hb'.le⟩
  have slice {U : ℝ × E 3 → E 3} (hU : ContinuousOn U S) {s : ℝ} (hs : s ∈ I) :
      AEStronglyMeasurable (fun x => U (s,x)) (volume.restrict G) :=
    (hU.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,subset_closure hx⟩)).aestronglyMeasurable ho.measurableSet
  have key (s : ℝ) (hs : s ∈ I) (x : E 3) (hx : x ∈ G) : HasDerivAt (fun r => inner ℝ (A (r,x)) (J x))
      (inner ℝ (D (s,x)) (J x)) s := by
    have der : HasDerivAt (fun r => A (r,x)) (D (s,x)) s :=
      (hc _ hs _ (subset_closure hx)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    simpa using der.inner ℝ (hasDerivAt_const s (J x))
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hJ := (Lp.stronglyMeasurable J).aestronglyMeasurable (μ := volume.restrict G)
  have hL : Integrable (fun x => ‖J x‖) (volume.restrict G) :=
    (((Lp.memLp J).restrict G).integrable (by norm_num)).norm
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict G)
    (F := fun s x => inner ℝ (A (s,x)) (J x)) (F' := fun s x => inner ℝ (D (s,x)) (J x))
    (bound := fun x => M*‖J x‖) hI _ _ _ _ (hL.const_mul M) _).2
  · exact mem_of_superset hI (fun s hs => (slice value hs).inner hJ)
  · apply (hL.const_mul N).mono' ((slice value ht).inner hJ)
    exact ae_restrict_of_forall_mem ho.measurableSet (fun x hx => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hN (t,x) ⟨ht,subset_closure hx⟩) (norm_nonneg _)))
  · exact (slice jet ht).inner hJ
  · exact ae_restrict_of_forall_mem ho.measurableSet (fun x hx s hs => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM (s,x) ⟨hs,subset_closure hx⟩) (norm_nonneg _)))
  · exact ae_restrict_of_forall_mem ho.measurableSet (fun x hx s hs => key s hs x hx)

/-- A full Faraday graph test differentiates the poloidal magnetic pairing
through the conductor vector potential, including the magnetic field in all
vacuum components. This uses only first joint derivatives of the interior flux. -/
theorem PhysicalData.poloidal_pairing_derivative (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (joint : ∀ s > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (s,y))
    (far : ∀ s > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w s (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w s) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    {F J : Field} (graph : CurlGraph d.conductor F J) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => inner ℝ (realizedField (d.poloidalField s)) F)
      (∫ x in d.conductor, inner ℝ (d.poloidalElectric t x) (J x)) t := by
  let A (p : ℝ × E 3) := d.wInterior p.1 (liftPhysical p.2) • rotationGenerator p.2
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx =>
    (d.mem_lift_conductor geo x).mpr hx).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have hA (s : ℝ) (hs : 0 < s) (x : E 3) (hx : x ∈ closure d.conductor) : ContDiffAt ℝ 1 A (s,x) :=
    ((joint s hs _ (lift hx)).comp (f := fun p : ℝ × E 3 => (p.1,liftPhysical p.2)) (s,x)
      (physical_space_time_lift_smooth.of_le (by simp)).contDiffAt).smul
        (rotation_generator_smooth.comp contDiff_snd |>.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
  have h := conductor_potential_integral_derivative geo.isOpen geo.bounded (a := t/2) (b := t+1)
    (half_lt_self ht) (by linarith) (fun s hs => hA s ((half_pos ht).trans_le hs.1)) J
  have same (s : ℝ) (hs : 0 < s) (x : E 3) (hx : x ∈ d.conductor) :
      A (s,x) = PhysicalData.toroidalFrom (d.w s) x := by
    rw [toroidal_reconstruction_generator]
    exact congrArg (· • rotationGenerator x) ((hm s hs.le _ (lift (subset_closure hx))).1)
  have timevalue : (fun s => inner ℝ (realizedField (d.poloidalField s)) F) =ᶠ[𝓝 t]
      fun s => ∫ x in d.conductor, inner ℝ (A (s,x)) (J x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    obtain ⟨K,R,hK,H⟩ := far s hs
    apply (poloidal_potential_test geo (htr s hs.le).1 hK H graph).trans
    exact setIntegral_congr_fun geo.isOpen.measurableSet (fun x hx => congrArg (fun z => inner ℝ z (J x)) (same s hs x hx).symm)
  apply (h.congr_of_eventuallyEq timevalue).congr_deriv
  apply setIntegral_congr_fun geo.isOpen.measurableSet
  intro x hx
  apply congrArg (fun z => inner ℝ z (J x))
  have restrictTime (U : ℝ × E 3 → E 3) (hu : DifferentiableAt ℝ U (t,x)) :
      HasDerivAt (fun r => U (r,x)) (fderiv ℝ U (t,x) (1,0)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have slice := restrictTime A (hA t ht x (subset_closure hx)).differentiableAt_one
  have htW := (time_slice_jet (joint t ht _ (lift (subset_closure hx))).differentiableAt_one).differentiableAt.hasDerivAt
  have eq : (fun r => d.w r (liftPhysical x)) =ᶠ[𝓝 t] fun r => d.wInterior r (liftPhysical x) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr using (hm r hr.le _ (lift (subset_closure hx))).1.symm
  rw [PhysicalData.poloidalElectric,toroidal_reconstruction_generator,eq.deriv_eq]
  apply slice.unique
  change HasDerivAt (fun r => d.wInterior r (liftPhysical x) • rotationGenerator x) _ t
  exact htW.smul_const (rotationGenerator x)

end Cowling
