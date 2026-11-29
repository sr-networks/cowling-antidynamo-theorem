module

public import Cowling.ClassicalEnergyRegularity
public import Cowling.ClassicalVacuumCoreGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A fixed smooth vacuum harmonic test pairs the two conductor traces by Green's
identity. The exterior potential needs only two spatial derivatives on its side
of each wall. The normal points from the conductor into the vacuum. -/
theorem PhysicalData.harmonic_wall_pair_of_parabolic_regularity (d : PhysicalData)
    (geo : Geometry d.conductor) (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hv : d.VacuumHarmonicity)
    {t : ℝ} (w : d.PoloidalParabolicRegularity t)
    (far : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0))
    {b : E 5 → ℝ} (reg : ContDiff ℝ ∞ b) (harm : VacuumHarmonicExtension (closure d.conductor5)ᶜ b b) :
    (∫ x, b x*fderiv ℝ (d.wInterior t) x (A.normal x) ∂(A.measure : Measure (E 5))) =
      ∫ x, d.wInterior t x*fderiv ℝ b x (A.normal x) ∂(A.measure : Measure (E 5)) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  have glob := (htr t w.positive.le).1
  let H : ClassicalDirichletProfile d.conductor5 (d.w t) := {
    value := d.w t
    harmonic := ⟨glob.continuous.continuousOn,fun x hx => (w.vacuum x hx).spatial,
      hv t w.positive.le,fun _ _ => rfl,far⟩
    regularAtWall := by
      intro x hx
      obtain ⟨W,hW,eq⟩ := w.exterior ⟨x,hx⟩
      have jets := d.poloidal_vacuum_first_jets htr w.positive hW.joint eq
      have fix : ContinuousAt (fun y : E 5 => (t,y)) x := continuousAt_const.prodMk continuousAt_id
      refine ⟨fun y => W (t,y),hW.spatial,?_⟩
      filter_upwards [(fix.tendsto.eventually jets).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hc using (hy hc).1 }
  let L := harm.selfProfile reg
  have pair := H.surface_symmetry L A ho hb (fun _ _ => ⟨_,glob.contDiffAt,EventuallyEq.rfl⟩)
    (fun _ _ => ⟨b,reg.contDiffAt.of_le (by simp),EventuallyEq.rfl⟩)
  have normal {g : E 5 → ℝ} (K : ClassicalDirichletProfile d.conductor5 g)
      {v : E 5 → ℝ} (same : K.value = v) (hg : ContDiff ℝ 1 v) (y : ↥(frontier d.conductor5)) :
      K.normalDerivative A ho hb y = fderiv ℝ v y (A.normal y) := by
    rw [A.normal_eq y]
    apply vacuum_normal_trace_unique ((K.normalDerivative_spec A ho hb).2 y)
    rw [same]
    exact vacuum_normal_trace_of_side ho geo.liftedBoundary y (hg.differentiable (by decide) _) EventuallyEq.rfl
  refine (integral_congr_ae (A.carried.mono (fun x hx => ?_))).trans (pair.trans (integral_congr_ae (A.carried.mono (fun x hx => ?_))))
  · let y : ↥(frontier d.conductor5) := ⟨x,hx⟩
    have e := open_side_first_jet ho (frontier_subset_closure hx) ((w.spatial x (frontier_subset_closure hx)).of_le (by decide)) glob.contDiffAt
      (show d.wInterior t =ᶠ[𝓝[d.conductor5] x] d.w t from
        mem_of_superset self_mem_nhdsWithin (fun z hz => (hm t w.positive.le z (subset_closure hz)).1))
    change b x*fderiv ℝ (d.wInterior t) x (A.normal x) = b x*H.normalDerivative A ho hb x
    rw [e.2,normal H (v := d.w t) rfl glob y]
  · let y : ↥(frontier d.conductor5) := ⟨x,hx⟩
    change d.w t x*L.normalDerivative A ho hb x = d.wInterior t x*fderiv ℝ b x (A.normal x)
    rw [normal L (v := b) rfl (reg.of_le (by simp)) y,(hm t w.positive.le x (frontier_subset_closure hx)).1]

/-- Differentiation commutes with integration against a finite measure carried
by a fixed compact set when the value and its time derivative are continuous on
a surrounding time slab. Only the restriction to that set enters the bound. -/
theorem compact_measure_integral_time {n : ℕ} {μ : Measure (E n)} [IsFiniteMeasure μ]
    {S : Set (E n)} (hS : IsCompact S) (support : ∀ᵐ x ∂μ, x ∈ S)
    {a t b : ℝ} (ha : a < t) (hb : t < b) {F D : ℝ × E n → ℝ}
    (value : ContinuousOn F (Icc a b ×ˢ S)) (jet : ContinuousOn D (Icc a b ×ˢ S))
    (der : ∀ s ∈ Icc a b, ∀ x ∈ S, HasDerivAt (fun r => F (r,x)) (D (s,x)) s) :
    HasDerivAt (fun s => ∫ x, F (s,x) ∂μ) (∫ x, D (t,x) ∂μ) t := by
  let I := Icc a b
  have near : I ∈ 𝓝 t := Icc_mem_nhds ha hb
  have ht : t ∈ I := ⟨ha.le,hb.le⟩
  have carried : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem support
  have slice {U : ℝ × E n → ℝ} (h : ContinuousOn U (I ×ˢ S)) {s : ℝ} (hs : s ∈ I) :
      ContinuousOn (fun x => U (s,x)) S :=
    h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
  obtain ⟨M,bound⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn jet
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M) near _ _ _ _ (integrable_const M) _).2
  · exact mem_of_superset near (fun s hs => carried ▸ (slice value hs).aestronglyMeasurable hS.measurableSet)
  · have h := (slice value ht).integrableOn_compact (μ := μ) hS
    rwa [IntegrableOn,carried] at h
  · exact carried ▸ (slice jet ht).aestronglyMeasurable hS.measurableSet
  · exact support.mono (fun x hx s hs => bound (s,x) ⟨hs,hx⟩)
  · exact support.mono (fun x hx s hs => der s hs x hx)

/-- The time derivative of the two conductor traces has the same Green pairing
against every smooth vacuum harmonic test. All time differentiations take place
on the conductor side of the fixed wall. -/
theorem PhysicalData.harmonic_wall_time_pair (d : PhysicalData)
    (geo : Geometry d.conductor) (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hv : d.VacuumHarmonicity)
    (w : ∀ s > (0:ℝ), d.PoloidalParabolicRegularity s)
    (joint : ∀ s > (0:ℝ), ∀ x ∈ frontier d.conductor5,
      SpatialTimeTwoAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (s,x))
    (far : ∀ s > (0:ℝ), Tendsto (d.w s) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0))
    {t : ℝ} (ht : 0 < t) {b : E 5 → ℝ} (reg : ContDiff ℝ ∞ b)
    (harm : VacuumHarmonicExtension (closure d.conductor5)ᶜ b b) :
    let u (x : E 5) := deriv (fun s => d.wInterior s x) t
    (∫ x, b x*fderiv ℝ u x (A.normal x) ∂(A.measure : Measure (E 5))) =
      ∫ x, u x*fderiv ℝ b x (A.normal x) ∂(A.measure : Measure (E 5)) := by
  intro u
  let W (p : ℝ × E 5) := d.wInterior p.1 p.2
  let U := timeSlicePartial W
  let V (p : ℝ × E 5) := ∑ i, spatialSlicePartial i W p*A.normal p.2 i
  let Vt (p : ℝ × E 5) := ∑ i, spatialSlicePartial i U p*A.normal p.2 i
  let Q (x : E 5) := fderiv ℝ b x (A.normal x)
  let I := Icc (t/2) (t+1)
  let S := frontier d.conductor5
  have hp {s : ℝ} (hs : s ∈ I) : 0 < s := (half_pos ht).trans_le hs.1
  have hS : IsCompact S := (d.lifted_conductor_open_bounded geo).2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have ncoord (p : ℝ × E 5) (i : Fin 5) : ContinuousAt (fun m : ℝ × E 5 => A.normal m.2 i) p :=
    ((EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).continuous.comp (A.normal_continuous.comp continuous_snd)).continuousAt
  have Qc : Continuous Q := (reg.continuous_fderiv (by simp)).clm_apply A.normal_continuous
  have eqN (f : E 5 → ℝ) (x : E 5) : fderiv ℝ f x (A.normal x) = ∑ i, spatialPartial i f x*A.normal x i := by
    rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,inner_eq_dot]; rfl
  have v₁ (p : ℝ × E 5) (h : p ∈ I ×ˢ S) : ContinuousAt V p := tendsto_finsetSum _ (fun i _ =>
    ((joint _ (hp h.1) _ h.2).point.spatialJoint i).continuousAt.mul (ncoord p i))
  have v₂ (p : ℝ × E 5) (h : p ∈ I ×ˢ S) : ContinuousAt Vt p := tendsto_finsetSum _ (fun i _ =>
    ((joint _ (hp h.1) _ h.2).point.mixed i).mul (ncoord p i))
  let μ : Measure (E 5) := A.measure
  have left : HasDerivAt (fun s => ∫ x, b x*V (s,x) ∂μ) (∫ x, b x*Vt (t,x) ∂μ) t := by
    apply compact_measure_integral_time (F := fun p => b p.2*V p) (D := fun p => b p.2*Vt p)
      hS A.carried (half_lt_self ht) (by linarith : t < t+1)
    · exact fun p h => ((reg.continuous.comp continuous_snd).continuousAt.mul (v₁ p h)).continuousWithinAt
    · exact fun p h => ((reg.continuous.comp continuous_snd).continuousAt.mul (v₂ p h)).continuousWithinAt
    · intro s hs x hx
      exact (HasDerivAt.fun_sum (fun i _ => ((joint s (hp hs) x hx).time_of_partial i).mul_const (A.normal x i))).const_mul (b x)
  have right : HasDerivAt (fun s => ∫ x, W (s,x)*Q x ∂μ) (∫ x, U (t,x)*Q x ∂μ) t := by
    apply compact_measure_integral_time (F := fun p => W p*Q p.2) (D := fun p => U p*Q p.2)
      hS A.carried (half_lt_self ht) (by linarith : t < t+1)
    · exact fun p h => (((joint _ (hp h.1) _ h.2).point.joint.continuousAt).mul
        (Qc.comp continuous_snd).continuousAt).continuousWithinAt
    · exact fun p h => (((timeSlicePartial_regular (m := 0) (joint _ (hp h.1) _ h.2).point.joint (by decide)).continuousAt).mul
        (Qc.comp continuous_snd).continuousAt).continuousWithinAt
    · intro s hs x hx
      exact (time_slice_jet ((joint _ (hp hs) _ hx).point.joint.differentiableAt_one)).differentiableAt.hasDerivAt.mul_const (Q x)
  have agree : (fun s => ∫ x, b x*V (s,x) ∂μ) =ᶠ[𝓝 t] fun s => ∫ x, W (s,x)*Q x ∂μ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h := d.harmonic_wall_pair_of_parabolic_regularity geo A hm htr hv (w s hs) (far s hs) reg harm
    simpa only [V,W,Q,μ,spatialSlicePartial,eqN (d.wInterior s)] using h
  have balance := left.deriv.symm.trans (agree.deriv_eq.trans right.deriv)
  simpa only [Vt,U,W,u,Q,μ,spatialSlicePartial,timeSlicePartial,eqN (fun x => deriv (fun s => d.wInterior s x) t)] using balance

end Cowling
