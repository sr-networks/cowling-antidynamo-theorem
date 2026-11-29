module

public import Cowling.ClassicalToroidalTrajectory
public import Cowling.ClassicalExteriorIncrement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- When the flux is jointly continuously differentiable, its reconstructed
field is jointly continuous throughout a neighborhood of the same point. -/
theorem poloidal_continuous_near {W : ℝ × E 5 → ℝ} {t : ℝ} {x : E 3}
    (h : ContDiffAt ℝ 1 W (t,liftPhysical x)) :
    ∀ᶠ p : ℝ × E 3 in 𝓝 (t,x),
      ContinuousAt (fun m : ℝ × E 3 => PhysicalData.poloidalFrom (fun y => W (m.1,y)) m.2) p :=
  ((physical_space_time_lift_smooth.continuous.tendsto (t,x)).eventually (h.eventually (by decide))).mono
    (fun _ hp => joint_poloidal_continuousAt hp)

theorem continuous_field_on_space_time_side {S : Set (E 3)} {B U : ℝ × E 3 → E 3} {z : ℝ × E 3}
    (hz : z.2 ∈ closure S) (hU : ∀ᶠ p in 𝓝 z, ContinuousAt U p)
    (hB : ∀ᶠ s in 𝓝 z.1, Continuous fun y => B (s,y))
    (eq : ∀ᶠ p in 𝓝 z, p.2 ∈ S → U p = B p) :
    ContinuousWithinAt B (univ ×ˢ closure S) z := by
  apply (hU.self_of_nhds).continuousWithinAt.congr_of_eventuallyEq_of_mem _ (show z ∈ univ ×ˢ closure S from ⟨mem_univ _,hz⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (side_values_from_local_continuity hU hB eq),self_mem_nhdsWithin] with p hp h
  exact (hp h.2).symm

theorem PhysicalData.vacuum_continuous_extension_of_parabolic_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (hr : d.PoloidalParabolicRegularity t) {x : E 3} (hx : x ∉ d.conductor) :
    ∃ u : ℝ × E 3 → E 3, (∀ᶠ p in 𝓝 (t,x), ContinuousAt u p) ∧ ∀ᶠ p in 𝓝 (t,x), p.2 ∉ closure d.conductor → u p = d.poloidalField p.1 p.2 := by
  by_cases hc : liftPhysical x ∈ closure d.conductor5
  · have wall : liftPhysical x ∈ frontier d.conductor5 := by
      rw [(d.lifted_conductor_open_bounded geo).1.frontier_eq]
      exact ⟨hc,fun h => hx ((d.mem_lift_conductor geo x).mp h)⟩
    obtain ⟨W,hW,he⟩ := hr.exterior ⟨_,wall⟩
    refine ⟨_,poloidal_continuous_near hW.joint,?_⟩
    have H := d.poloidal_vacuum_first_jets htr hr.positive hW.joint he
    filter_upwards [(physical_space_time_lift_smooth.continuous.tendsto (t,x)).eventually H] with p hp hxv
    obtain ⟨a,b⟩ := hp (subset_closure (physical_meridian_vacuum d p.2 (meridional_point_in_vacuum d geo hxv)))
    change W (p.1,liftPhysical p.2) = d.w p.1 (liftPhysical p.2) at a
    change fderiv ℝ (fun y => W (p.1,y)) (liftPhysical p.2) = fderiv ℝ (d.w p.1) (liftPhysical p.2) at b
    simp only [PhysicalData.poloidalField,PhysicalData.poloidalFrom,spatialPartial,a,b]
  · exact ⟨_,poloidal_continuous_near (W := fun m => d.w m.1 m.2) (hr.vacuum _ hc).joint,Eventually.of_forall (fun _ _ => rfl)⟩

theorem PhysicalCavitySections.magnetic_continuity_of_parabolic_regularity {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hr : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (reg : d.ToroidalPowerRegularity)
    {s b : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Icc s b ×ˢ univ) := by
  let D := d.conductor
  let V := (closure D)ᶜ
  let B (p : ℝ × E 3) := d.magneticField p.1 p.2
  have space (t : ℝ) (ht : 0 < t) : ∀ᶠ r in 𝓝 t, Continuous fun x => B (r,x) :=
    mem_of_superset (Ioi_mem_nhds ht) (fun r h => d.matched_field_continuous htr (le_of_lt h))
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun y hy =>
    (d.mem_lift_conductor geo y).mpr hy).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have inside : ContinuousOn B (Icc s b ×ˢ closure D) := by
    intro p hp
    have ht := hs.trans_le hp.1.1
    have hy := lift hp.2
    have pol := poloidal_continuous_near (W := fun m => d.wInterior m.1 m.2) ((hr _ ht).interior _ hy).joint
    have tor : ContDiffAt ℝ 1 (fun m : ℝ × E 3 => PhysicalData.toroidalFrom (d.qInterior m.1) m.2) p := by
      simp only [toroidal_reconstruction_generator]
      have scalar : ContDiffAt ℝ 1 (fun m : ℝ × E 3 => d.qInterior m.1 (liftPhysical m.2)) p :=
        (reg.joint _ ht _ hy).comp (f := fun m : ℝ × E 3 => (m.1,liftPhysical m.2)) p
          (physical_space_time_lift_smooth.of_le (by simp)).contDiffAt
      exact scalar.smul (rotation_generator_smooth.comp contDiff_snd |>.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
    apply (continuous_field_on_space_time_side (B := B) (S := D) hp.2 ((pol.and (tor.eventually (by decide))).mono (fun _ h => h.1.add h.2.continuousAt)) (space _ ht) ?_).mono
      (prod_mono (subset_univ _) Subset.rfl)
    filter_upwards [(continuous_fst.tendsto p).eventually (Ioi_mem_nhds ht)] with q h hD
    exact (d.interior_field_and_current geo hm (le_of_lt h)).1 hD
  have outside : ContinuousOn B (Icc s b ×ˢ closure V) := by
    intro p hp
    have ht := hs.trans_le hp.1.1
    have hx : p.2 ∉ d.conductor := by
      have H := hp.2
      change p.2 ∈ closure (closure d.conductor)ᶜ at H
      rwa [geometry_vacuum_closure geo] at H
    obtain ⟨u,hu,a⟩ := d.vacuum_continuous_extension_of_parabolic_regularity geo htr (hr _ ht) hx
    obtain ⟨v,hv,b⟩ := P.vacuum_toroidal_joint_extension vac hm htr reg ht hx
    apply (continuous_field_on_space_time_side (B := B) (S := V) hp.2 ((hu.and (hv.eventually (by decide))).mono (fun _ h => h.1.add h.2.continuousAt)) (space _ ht) ?_).mono
      (prod_mono (subset_univ _) Subset.rfl)
    exact (a.and b).mono (fun q ⟨i,j⟩ h => congrArg₂ (·+·) (i h) (j h))
  have both := inside.union_of_isClosed outside (isClosed_Icc.prod isClosed_closure) (isClosed_Icc.prod isClosed_closure)
  apply both.mono
  intro p hp
  by_cases hx : p.2 ∈ closure D
  · exact Or.inl ⟨hp.1,hx⟩
  · exact Or.inr ⟨hp.1,subset_closure hx⟩

/-- Local joint continuity and the physical exterior decay give continuity in
the whole-space energy norm up to the initial time. The proof only uses first
time derivatives of the flux in the far vacuum. -/
theorem PhysicalCavitySections.parabolic_magnetic_trajectory {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (w : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (far : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) :
    ContinuousOn d.magneticTrajectory (Ici 0) ∧
      ∀ t ≥ (0:ℝ), d.magneticTrajectory t =ᵐ[volume] d.magneticField t := by
  have measurable (t : ℝ) (ht : 0 ≤ t) := (d.matched_field_continuous htr ht).aestronglyMeasurable (μ := volume)
  have L₀ := (memLp_two_iff_integrable_sq_norm (measurable 0 le_rfl)).mpr h₀
  refine ⟨?_,?_⟩
  · have slab (T : ℝ) (hT : 0 < T) : ContinuousOn d.magneticTrajectory (Icc 0 T) := by
      have bc := continuousOn_closed_initial_slab (T := T) (fun x _ => initial x)
        (fun a ha b => P.magnetic_continuity_of_parabolic_regularity vac hm htr w q (b := b) ha)
      obtain ⟨C,R,hC,tail⟩ := d.uniform_poloidal_exterior_bound htr far time hT
      obtain ⟨R',tor⟩ := P.toroidal_field_compact_slab vac
      let S := closedBall (0:E 3) (max R R')
      obtain ⟨N,bound⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E 3) (max R R'))).exists_bound_of_continuousOn
        (bc.mono (prod_mono Subset.rfl (subset_univ _)))
      let U (x : E 3) := S.indicator (fun _ => |N|) x+C*((1+‖x‖)^3)⁻¹+‖d.magneticField 0 x‖
      have comp : MemLp (S.indicator (fun _ : E 3 => |N|)) 2 volume := memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
        (.inr measure_closedBall_lt_top.ne)
      have hU : MemLp U 2 volume := (comp.add (exterior_profile_memLp.const_mul C)).add L₀.norm
      apply realized_continuousOn hU (fun t h => measurable t h.1)
      · intro t ht
        apply ae_of_all
        intro x
        have non : 0 ≤ S.indicator (fun _ : E 3 => |N|) x := indicator_nonneg (fun _ _ => abs_nonneg N) x
        have hp : 0 ≤ C*((1+‖x‖)^3)⁻¹ := by positivity
        rcases eq_or_lt_of_le ht.1 with rfl|ht₀
        · dsimp only [U]; linarith only [non,hp]
        by_cases hx : x ∈ S
        · simp only [U,indicator_of_mem hx]
          linarith only [bound (t,x) ⟨ht,hx⟩,le_abs_self N,hp,norm_nonneg (d.magneticField 0 x)]
        · have outside := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
          have htor := tor t ht.1 x (lt_of_le_of_lt (le_max_right ..) outside)
          have hpol := tail t ⟨ht₀,ht.2⟩ x (lt_of_le_of_lt (le_max_left ..) outside)
          rw [PhysicalData.magneticField,htor,add_zero]
          exact hpol.trans (by simp only [U,indicator_of_notMem hx,zero_add,div_eq_mul_inv]; exact le_add_of_nonneg_right (norm_nonneg _))
      · exact ae_of_all _ (fun x => bc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,mem_univ x⟩))
    intro t ht
    apply (slab (t+1) (by linarith [show 0 ≤ t from ht]) t ⟨ht,by linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t+1))] with s hs hs' using ⟨hs,le_of_lt hs'⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl|ht
    · exact realizedField_rep L₀
    obtain ⟨K,R,hK,H⟩ := far t ht
    exact realizedField_rep ((memLp_two_iff_integrable_sq_norm (measurable t ht.le)).mpr
      (P.finite_energy_of_poloidal_falloff vac htr ht.le hK H))

end Cowling
