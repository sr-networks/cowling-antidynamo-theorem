module

public import Cowling.ClassicalMagneticTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem PhysicalData.toroidal_field_continuous (d : PhysicalData) (htr : d.TransmissionRegularity)
    {t : ℝ} (ht : 0 ≤ t) : Continuous (d.toroidalField t) := by
  rw [PhysicalData.toroidalField,funext (toroidal_reconstruction_generator (d.q t))]
  exact ((htr t ht).2.comp (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)).smul rotation_generator_smooth.continuous

/-- The scalar conductor extension is a joint representative of the physical
toroidal field through every conductor wall at positive times. -/
theorem PhysicalData.interior_toroidal_extension (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (reg : d.ToroidalPowerRegularity)
    {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∈ closure d.conductor) :
    ∃ U : ℝ × E 3 → E 3, ContDiffAt ℝ 1 U (t,x) ∧ ∀ᶠ p in 𝓝 (t,x),
        p.2 ∈ closure d.conductor → U p = d.toroidalField p.1 p.2 := by
  let U (p : ℝ × E 3) := d.qInterior p.1 (liftPhysical p.2) • rotationGenerator p.2
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx =>
    (d.mem_lift_conductor geo x).mpr hx).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  refine ⟨U,?_,?_⟩
  · exact ((reg.joint t ht _ (lift hx)).comp (f := fun p : ℝ × E 3 => (p.1,liftPhysical p.2)) (t,x)
      (physical_space_time_lift_smooth.of_le (by simp)).contDiffAt).smul
        (rotation_generator_smooth.comp contDiff_snd |>.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
  · filter_upwards [(continuous_fst.tendsto (t,x)).eventually (Ioi_mem_nhds ht)] with p hp hx
    rw [PhysicalData.toroidalField,toroidal_reconstruction_generator]
    exact congrArg (· • rotationGenerator p.2) (hm p.1 hp.le _ (lift hx)).2

/-- The physical toroidal field and its single time derivative match at every
wall. These statements use only the regularity of the toroidal scalar. -/
theorem PhysicalCavitySections.toroidal_field_time_continuous {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (reg : d.ToroidalPowerRegularity)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × E 3 => (d.toroidalField p.1 p.2,deriv (fun r => d.toroidalField r p.2) p.1))
      (Icc a b ×ˢ univ) := by
  let V := (closure d.conductor)ᶜ
  let B (p : ℝ × E 3) := d.toroidalField p.1 p.2
  let A (p : ℝ × E 3) := (B p,deriv (fun r => B (r,p.2)) p.1)
  have space (p : ℝ × E 3) (hp : 0 < p.1) : ∀ᶠ r in 𝓝 p.1, Continuous fun y => B (r,y) :=
    mem_of_superset (Ioi_mem_nhds hp) (fun _ h => d.toroidal_field_continuous htr (le_of_lt h))
  have inside : ContinuousOn A (Icc a b ×ˢ closure d.conductor) := by
    intro p hp
    have ht := ha.trans_le hp.1.1
    obtain ⟨U,hU,eq⟩ := d.interior_toroidal_extension geo hm reg ht hp.2
    apply (field_and_time_derivative_continuous_on_side (B := B) hp.2 hU (space p ht)
      (eq.mono (fun _ h _hx => h (subset_closure _hx)))).mono (prod_mono (subset_univ _) Subset.rfl)
  have outside : ContinuousOn A (Icc a b ×ˢ closure V) := by
    intro p hp
    have ht := ha.trans_le hp.1.1
    have hx : p.2 ∉ d.conductor := by
      have H := hp.2
      change p.2 ∈ closure (closure d.conductor)ᶜ at H
      rwa [geometry_vacuum_closure geo] at H
    obtain ⟨U,hU,eq⟩ := P.vacuum_toroidal_joint_extension vac hm htr reg ht hx
    exact (field_and_time_derivative_continuous_on_side (B := B) hp.2 hU (space p ht) eq).mono
      (prod_mono (subset_univ _) Subset.rfl)
  apply (inside.union_of_isClosed outside (isClosed_Icc.prod isClosed_closure) (isClosed_Icc.prod isClosed_closure)).mono
  intro p hp
  by_cases hx : p.2 ∈ closure d.conductor
  · exact Or.inl ⟨hp.1,hx⟩
  · exact Or.inr ⟨hp.1,subset_closure hx⟩

theorem PhysicalCavitySections.toroidal_field_time_differentiable {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (reg : d.ToroidalPowerRegularity)
    {t : ℝ} (ht : 0 < t) (x : E 3) : DifferentiableAt ℝ (fun s => d.toroidalField s x) t := by
  have loc (U : ℝ × E 3 → E 3) (hU : ContDiffAt ℝ 1 U (t,x))
      (he : ∀ᶠ s in 𝓝 t, U (s,x) = d.toroidalField s x) : DifferentiableAt ℝ (fun s => d.toroidalField s x) t :=
    (hU.differentiableAt_one.comp (f := fun s => (s,x)) t (differentiableAt_id.prodMk (differentiableAt_const x))).congr_of_eventuallyEq (he.mono (fun _ h => h.symm))
  have inc : ContinuousAt (fun s : ℝ => (s,x)) t := continuousAt_id.prodMk continuousAt_const
  by_cases hx : x ∈ closure d.conductor
  · obtain ⟨U,hU,eq⟩ := d.interior_toroidal_extension geo hm reg ht hx
    exact loc U hU ((inc.tendsto.eventually eq).mono (fun _ h => h hx))
  · obtain ⟨U,hU,eq⟩ := P.vacuum_toroidal_joint_extension vac hm htr reg ht (fun h => hx (subset_closure h))
    exact loc U hU ((inc.tendsto.eventually eq).mono (fun _ h => h hx))

/-- The ordinary exterior carries zero toroidal field at every time. A single
ball contains the conductor and every toroidal vacuum component. -/
theorem PhysicalCavitySections.toroidal_field_compact_slab {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d) :
    ∃ R : ℝ, ∀ s ≥ (0:ℝ), ∀ x : E 3, R < ‖x‖ → d.toroidalField s x = 0 := by
  obtain ⟨R,H⟩ := ordinary_far_field geo c (fun j => (P.domains.cavity j).2.1)
  refine ⟨R,?_⟩
  intro s hs x hx
  obtain ⟨hcl,hc⟩ := H x hx
  have hz := physical_meridian_vacuum d x (meridional_point_in_vacuum d geo hcl)
  have hq := (vac s hs _ hz).2 (fun j hj => hc j (show physicalMeridian x ∈ c.crossSection j by
    rwa [←(physical_meridian_lift_coordinates x).1]))
  rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,hq,zero_smul]

/-- The toroidal trajectory has finite magnetic energy at every positive time,
since a fixed ball contains all its nonzero vacuum circulations. -/
theorem PhysicalCavitySections.toroidal_field_memLp {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) {t : ℝ} (ht : 0 ≤ t) : MemLp (d.toroidalField t) 2 volume := by
  obtain ⟨R,H⟩ := P.toroidal_field_compact_slab vac
  apply (d.toroidal_field_continuous htr ht).memLp_of_hasCompactSupport
  apply (isCompact_closedBall (0:E 3) R).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt (fun h => hx (H t ht x h)))

/-- On every positive time slab the scalar toroidal equation has a strong
time derivative in the whole magnetic Hilbert space, including its cavity values. -/
theorem PhysicalCavitySections.toroidal_trajectory_derivative {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (reg : d.ToroidalPowerRegularity)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => realizedField (d.toroidalField r))
      (realizedField (fun x => deriv (fun r => d.toroidalField r x) t)) t := by
  let a := t/2
  have ha : 0 < a := half_pos ht
  let f (s : ℝ) := d.toroidalField (s+a)
  let D (s : ℝ) (x : E 3) := deriv (fun r => d.toroidalField r x) (s+a)
  obtain ⟨R,far⟩ := P.toroidal_field_compact_slab vac
  have pos (s : ℝ) (hs : 0 ≤ s) : 0 < s+a := add_pos_of_nonneg_of_pos hs ha
  have hmeas (s : ℝ) (hs : 0 ≤ s) : AEStronglyMeasurable (f s) volume :=
    (d.toroidal_field_continuous htr (pos s hs).le).aestronglyMeasurable
  have h0 : MemLp (f 0) 2 volume := P.toroidal_field_memLp vac htr (pos 0 le_rfl).le
  have data (T : ℝ) (hT : 0 < T) : ∃ U : E 3 → ℝ, MemLp U 2 volume ∧
      ∀ᵐ x ∂volume, ContinuousOn (fun s => f s x) (Icc 0 T) ∧
        ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => f r x) (D s x) s ∧ ‖D s x‖ ≤ U x := by
    have cont := P.toroidal_field_time_continuous vac hm htr reg (b := T+a) ha
    let box := closedBall (0:E 3) R
    obtain ⟨N,hN⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E 3) R)).exists_bound_of_continuousOn
      (cont.snd.mono (prod_mono Subset.rfl (subset_univ _)))
    refine ⟨box.indicator (fun _ => N),memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet N
      (.inr measure_closedBall_lt_top.ne),ae_of_all _ (fun x => ⟨?_,?_⟩)⟩
    · exact cont.fst.comp ((continuous_id.add_const a).prodMk continuous_const).continuousOn
        (fun u hs => (show (u+a,x) ∈ Icc a (T+a) ×ˢ univ from ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,mem_univ x⟩))
    · intro s hs
      have dH := (P.toroidal_field_time_differentiable vac hm htr reg (pos s hs.1.le) x).hasDerivAt
      refine ⟨?_,?_⟩
      · simpa only [f,D,Function.comp_def,mul_one,one_smul,smul_eq_mul] using dH.scomp s ((hasDerivAt_id' s).add_const a)
      · by_cases hx : x ∈ box
        · rw [indicator_of_mem hx]
          exact hN (s+a,x) ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hx⟩
        · rw [indicator_of_notMem hx]
          have hR := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
          have eq : (fun r => d.toroidalField r x) =ᶠ[𝓝 (s+a)] (fun _ => (0:E 3)) := by
            filter_upwards [Ioi_mem_nhds (pos s hs.1.le)] with r hr using far r hr.le x hR
          simp only [D,eq.deriv_eq,deriv_const,norm_zero,le_rfl]
  obtain ⟨_,_,diff⟩ := classical_magnetic_trajectory h0 hmeas data
  have h := (diff (t-a) (sub_pos.mpr (half_lt_self ht))).scomp t ((hasDerivAt_id' t).sub_const a)
  simpa only [f,D,Function.comp_def,sub_add_cancel,one_smul] using h

end Cowling
