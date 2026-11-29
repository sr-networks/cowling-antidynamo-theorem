module

public import Cowling.ClassicalVacuumPoissonMass
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A nonnegative subharmonic function that vanishes sufficiently far out in
the vacuum obeys a local integral bound by its boundary values. The constant
is uniform over the functions and the radii of their supports. -/
theorem ConductorWallArea.local_subharmonic_mass {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {v : E 5 → ℝ},
      ContinuousOn v (closure (closure G)ᶜ) → (∀ x ∈ (closure G)ᶜ, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ frontier G, SmoothSideAt 2 v (closure (closure G)ᶜ) x) →
      (∀ x ∈ closure (closure G)ᶜ, 0 ≤ v x) → (∀ x ∈ (closure G)ᶜ, 0 ≤ laplacian v x) →
      (∃ R : ℝ, ∀ x ∈ (closure G)ᶜ, R ≤ ‖x‖ → v x = 0) →
      (∫ x in K ∩ (closure G)ᶜ, v x) ≤ M*∫ x, v x ∂(A.measure : Measure (E 5)) := by
  obtain ⟨F,c,δ,hc,hδ,hF,hk,hwall,hFc,hΔ,hlo⟩ := vacuum_constant_wall_volume_test ho hw hb hn hK
  let D := (closure G)ᶜ
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have hdsub : D ⊆ Gᶜ := compl_subset_compl.mpr subset_closure
  have hΓ (x : E 5) (hx : x ∈ frontier G) : x ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ hx)
  let ν : Measure (E 5) := A.measure
  let J (x : E 5) := fderiv ℝ F x (A.normal x)
  have hs : Continuous J := (hF.continuous_fderiv (by simp)).clm_apply A.normal_continuous
  obtain ⟨m,hm⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hs.continuousOn
  let m' := |m|+1
  have hm' : 0 < m' := by dsimp [m']; positivity
  refine ⟨m'/δ,div_pos hm' hδ,?_⟩
  rintro v hv hreg hside hpos hsub ⟨R,hR⟩
  obtain ⟨Q,_,hQ⟩ := A.normal_trace_exists ho hb hside
  obtain ⟨a,ha,ha'⟩ := hk.isBounded.exists_pos_norm_le
  obtain ⟨b,_,hb'⟩ := hb.closure.exists_pos_norm_le
  let S := max a (max b R)
  have hS : 0 < S := lt_of_lt_of_le ha (le_max_left ..)
  let β : ContDiffBump (0 : E 5) := ⟨S+1,S+2,by linarith,by linarith⟩
  let W (x : E 5) := c*β x-F x
  have hW : ContDiff ℝ 2 W := (contDiff_const.mul β.contDiff).sub (hF.of_le (by simp))
  have hWk : HasCompactSupport W := (β.hasCompactSupport.mul_left (f := fun _ => c)).sub hk
  have hone {x : E 5} (hx : ‖x‖ ≤ S) : (β : E 5 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    have hb : x ∈ ball (0 : E 5) (S+1) := by rw [mem_ball,dist_zero_right]; linarith only [hx]
    filter_upwards [isOpen_ball.mem_nhds hb] with y hy using β.one_of_mem_closedBall (ball_subset_closedBall hy)
  have heW {x : E 5} (hx : ‖x‖ ≤ S) : W =ᶠ[𝓝 x] (fun y => c-F y) :=
    (hone hx).mono (fun y hy => by dsimp only [W]; rw [hy,mul_one])
  have hWpos {x : E 5} (hx : x ∈ D) : 0 ≤ W x := by
    by_cases hh : x ∈ tsupport F
    · rw [(heW ((ha' x hh).trans (le_max_left ..))).eq_of_nhds]
      exact sub_nonneg.mpr (hFc x (hdsub hx))
    · change 0 ≤ c*β x-F x
      rw [image_eq_zero_of_notMem_tsupport hh,sub_zero]
      exact mul_nonneg hc.le β.nonneg
  let P (x : E 5) := -(v x*laplacian W x-W x*laplacian v x)
  have hbulk {x : E 5} (hx : x ∈ D) : v x*laplacian F x ≤ P x := by
    have hz : v x*laplacian W x = -(v x*laplacian F x) := by
      by_cases hxs : ‖x‖ ≤ S
      · rw [cartesian_laplacian_congr_near (heW hxs),cartesian_laplacian_sub (f := fun _ => c) contDiffAt_const (hF.contDiffAt.of_le (by simp)),
          cartesian_laplacian_constant]
        ring
      · rw [hR x hx (((le_max_right b R).trans (le_max_right a (max b R))).trans (le_of_not_ge hxs)),zero_mul,zero_mul,neg_zero]
    dsimp only [P]
    rw [hz]
    linarith only [mul_nonneg (hWpos hx) (hsub x hx)]
  obtain ⟨hi,he⟩ := A.exterior_second_green ho hreg hside hQ hW hWk
  have hI : IntegrableOn P D volume := hi.neg
  have hib : IntegrableOn v (K ∩ D) volume := ((hv.mono inter_subset_right).integrableOn_compact
    (hK.inter_right (isClosed_closure (s := D)))).mono_set (inter_subset_inter_right K subset_closure)
  have hlow : δ*(∫ x in K ∩ D, v x) ≤ ∫ x in D, P x := calc
    _ = ∫ x in K ∩ D, δ*v x := (integral_const_mul ..).symm
    _ ≤ ∫ x in K ∩ D, P x := by
      apply setIntegral_mono_on (hib.const_mul δ) (hI.mono_set inter_subset_right) (hK.measurableSet.inter hD.measurableSet)
      intro x hx
      rw [mul_comm δ]
      exact (mul_le_mul_of_nonneg_left (hlo x ⟨hx.1,hdsub hx.2⟩) (hpos x (subset_closure hx.2))).trans (hbulk hx.2)
    _ ≤ _ := setIntegral_mono_set hI (ae_restrict_of_forall_mem hD.measurableSet
      (fun x hx => (mul_nonneg (hpos x (subset_closure hx)) (hΔ x (hdsub hx))).trans (hbulk hx))) (ae_of_all _ (fun _ hx => hx.2))
  obtain ⟨B,hB,hbv⟩ := compact_smooth_side_representative (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) hside
  have hvB : B =ᵐ[ν] v := A.carried.mono (fun x hx => (hbv x hx).self_of_nhdsWithin (hΓ x hx))
  have hvI : Integrable v ν := (A.integrable_continuous hb hB.continuous).congr hvB
  have hvJ : Integrable (fun x => -(v x*J x)) ν := ((A.integrable_continuous hb (hB.continuous.mul hs)).congr
    (hvB.mono (fun x hx => congrArg (· * J x) hx))).neg
  have hface : (∫ x in D, P x) = ∫ x, -(v x*J x) ∂ν := by
    change (∫ x in D, -(v x*laplacian W x-W x*laplacian v x)) = _
    rw [integral_neg,he]
    apply integral_congr_ae (A.carried.mono _)
    intro x hx
    have hwN := heW ((hb' x (frontier_subset_closure hx)).trans ((le_max_left b R).trans (le_max_right ..)))
    have hz : W x = 0 := hwN.eq_of_nhds.trans (sub_eq_zero.mpr (hwall x hx).symm)
    change v x*fderiv ℝ W x (A.normal x)-W x*Q x = -(v x*J x)
    rw [hz,zero_mul,sub_zero,hwN.fderiv_eq (𝕜 := ℝ),fderiv_fun_sub (differentiableAt_const c) (hF.differentiable (by simp) _)]
    simp [J]
  have hsurf : (∫ x, -(v x*J x) ∂ν) ≤ m'*(∫ x, v x ∂ν) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hvJ (hvI.const_mul m')
    filter_upwards [A.carried] with x hx
    change -(v x*J x) ≤ m'*v x
    have hJ : -J x ≤ m' := (neg_le_abs _).trans ((hm x (frontier_subset_closure hx)).trans
      (by dsimp [m']; linarith only [le_abs_self m]))
    calc
      _ = v x*(-J x) := (mul_neg ..).symm
      _ ≤ v x*m' := mul_le_mul_of_nonneg_left hJ (hpos x (hΓ x hx))
      _ = _ := mul_comm ..
  apply le_of_mul_le_mul_left (a := δ) _ hδ
  calc
    _ ≤ m'*(∫ x, v x ∂ν) := (hlow.trans_eq hface).trans hsurf
    _ = _ := by dsimp only [ν]; field_simp

/-- This smooth convex truncation vanishes below a positive threshold and
approximates the identity on the positive half-line with a uniform error. -/
theorem vacuum_convex_truncation_with_slope {a : ℝ} (ha : 0 < a) :
    ∃ T : ℝ → ℝ, ContDiff ℝ 2 T ∧ (∀ s ≤ a, T s = 0 ∧ deriv T s = 0) ∧
      (∀ s, 0 ≤ deriv T s ∧ deriv T s ≤ 1 ∧ 0 ≤ deriv (deriv T) s) ∧
      ∀ s ≥ 0, 0 ≤ T s ∧ T s ≤ s ∧ s ≤ T s+2*a := by
  let g (s : ℝ) := Real.smoothTransition (s/a-1)
  have hgc : ContDiff ℝ 1 g := Real.smoothTransition.contDiff.comp ((contDiff_id.div_const a).sub contDiff_const)
  have hg := hgc.continuous
  let T (s : ℝ) := ∫ y in (0:ℝ)..s, g y
  have hT (s) : HasDerivAt T (g s) s := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hd : deriv T = g := funext (fun s => (hT s).deriv)
  have hsm : ContDiff ℝ 2 T := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    exact ⟨fun s => (hT s).differentiableAt,by simp,hd.symm ▸ hgc⟩
  have hgmono : Monotone g := fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right h ha.le) 1)
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ T s := intervalIntegral.integral_nonneg hs (fun _ _ => Real.smoothTransition.nonneg _)
  refine ⟨T,hsm,?_,fun s => hd ▸ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _,hgmono.deriv_nonneg⟩,?_⟩
  · intro s hs
    refine ⟨?_,hd ▸ Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one ha).mpr hs))⟩
    change (∫ y in (0:ℝ)..s, g y) = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => ?_),intervalIntegral.integral_zero]
    apply Real.smoothTransition.zero_of_nonpos
    exact sub_nonpos.mpr ((div_le_one ha).mpr (hy.2.trans (sup_le ha.le hs)))
  · intro s hs
    refine ⟨hpos hs,?_,?_⟩
    · have hh := intervalIntegral.integral_mono_on hs (hg.intervalIntegrable (μ := volume) 0 s)
          (continuous_const.intervalIntegrable (μ := volume) 0 s) (fun y _ => Real.smoothTransition.le_one (y/a-1))
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using hh
    · by_cases ht : 2*a ≤ s
      · have he : (∫ y in (2*a)..s, g y) = s-2*a := by
          rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun y hy => ?_),intervalIntegral.integral_const]
          · simp
          · apply Real.smoothTransition.one_of_one_le
            have hb := ((le_div_iff₀ ha).mpr (show 2*a ≤ y from (uIcc_of_le ht ▸ hy).1))
            linarith only [hb]
        have hi := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 (2*a)) (hg.intervalIntegrable (2*a) s)
        change T (2*a)+(∫ y in (2*a)..s, g y) = T s at hi
        rw [he] at hi
        linarith only [hi,hpos (show 0 ≤ 2*a by positivity)]
      · linarith only [hpos hs,lt_of_not_ge ht]

/-- The convex truncation has a uniform error on the positive half-line. -/
theorem vacuum_convex_truncation {a : ℝ} (ha : 0 < a) :
    ∃ T : ℝ → ℝ, ContDiff ℝ 2 T ∧ (∀ s ≤ a, T s = 0) ∧
      (∀ s, 0 ≤ deriv T s ∧ 0 ≤ deriv (deriv T) s) ∧
      ∀ s ≥ 0, 0 ≤ T s ∧ T s ≤ s ∧ s ≤ T s+2*a := by

  obtain ⟨T,hT,hzero,hd,hbound⟩ := vacuum_convex_truncation_with_slope ha
  exact ⟨T,hT,fun s hs => (hzero s hs).1,fun s => ⟨(hd s).1,(hd s).2.2⟩,hbound⟩

/-- A scalar continuous up to the wall from the vacuum is integrable for
the wall measure. -/
theorem ConductorWallArea.integrable_vacuum_trace {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {v : E 5 → ℝ} (hv : ContinuousOn v (closure (closure G)ᶜ)) :
    Integrable v (A.measure : Measure (E 5)) := by
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hf : ContinuousOn v (frontier G) := hv.mono (fun x hx => frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ hx))
  have hi := hf.integrableOn_compact (μ := (A.measure : Measure (E 5))) hc
  simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem A.carried] using hi

/-- The same mass estimate holds for every nonnegative classical
subharmonic function tending to zero in the vacuum. Second regularity and
subharmonicity are needed only at positive values. Convex truncation also
removes the far-field tail with no prescribed rate of decay. -/
theorem ConductorWallArea.decaying_subharmonic_mass {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {v : E 5 → ℝ},
      ContinuousOn v (closure (closure G)ᶜ) → (∀ x ∈ (closure G)ᶜ, 0 < v x → ContDiffAt ℝ 2 v x) →
      (∀ x ∈ frontier G, 0 < v x → SmoothSideAt 2 v (closure (closure G)ᶜ) x) →
      (∀ x ∈ closure (closure G)ᶜ, 0 ≤ v x) → (∀ x ∈ (closure G)ᶜ, 0 < v x → 0 ≤ laplacian v x) →
      Tendsto v (vacuumInfinity (closure G)ᶜ) (𝓝 0) →
      (∫ x in K ∩ (closure G)ᶜ, v x) ≤ M*∫ x, v x ∂(A.measure : Measure (E 5)) := by
  obtain ⟨M,hM,hbound⟩ := A.local_subharmonic_mass ho hb hn hK
  refine ⟨M,hM,?_⟩
  intro v hv hreg hside hpos hsub hfar
  let D := (closure G)ᶜ
  let S := K ∩ D
  let ν : Measure (E 5) := A.measure
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have hS : MeasurableSet S := hK.measurableSet.inter hD.measurableSet
  have hΓ (x : E 5) (hx : x ∈ frontier G) : x ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ hx)
  have localInt {f : E 5 → ℝ} (hf : ContinuousOn f (closure D)) : IntegrableOn f S volume :=
    ((hf.mono inter_subset_right).integrableOn_compact (hK.inter_right (isClosed_closure (s := D)))).mono_set
      (inter_subset_inter_right K subset_closure)
  have hvi : Integrable v ν := A.integrable_vacuum_trace ho hb hv
  have hε {ε : ℝ} (hε : 0 < ε) : (∫ x in S, v x) ≤ M*(∫ x, v x ∂ν)+volume.real S*(2*ε) := by
    obtain ⟨T,hT,hz,hd,happ⟩ := vacuum_convex_truncation hε
    let w := T ∘ v
    have hwc : ContinuousOn w (closure D) := hT.continuous.comp_continuousOn hv
    have hcut {x : E 5} (hx : x ∈ closure D) (hn : ¬0 < v x) : w =ᶠ[𝓝[closure D] x] fun _ => 0 :=
      ((hv x hx).eventually (Iio_mem_nhds (lt_of_le_of_lt (le_of_not_gt hn) hε))).mono (fun y hy => hz _ hy.le)
    have hint {x : E 5} (hx : x ∈ D) (hn : ¬0 < v x) : w =ᶠ[𝓝 x] fun _ => 0 := by
      simpa only [nhdsWithin_eq_nhds.mpr (mem_of_superset (hD.mem_nhds hx) subset_closure)] using hcut (subset_closure hx) hn
    have hwr (x : E 5) (hx : x ∈ D) : ContDiffAt ℝ 2 w x := by
      by_cases hp : 0 < v x
      · exact hT.contDiffAt.comp x (hreg x hx hp)
      · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hint hx hp)
    have hws (x : E 5) (hx : x ∈ frontier G) : SmoothSideAt 2 w (closure D) x := by
      by_cases hp : 0 < v x
      · obtain ⟨f,hf,he⟩ := hside x hx hp
        exact ⟨T ∘ f,hT.contDiffAt.comp x hf,he.fun_comp T⟩
      · exact ⟨fun _ => 0,contDiffAt_const,(hcut (hΓ x hx) hp).symm⟩
    have hwsub (x : E 5) (hx : x ∈ D) : 0 ≤ laplacian w x := by
      by_cases hp : 0 < v x
      · have hcder : ContDiff ℝ 1 (deriv T) := ContDiff.deriv' (n := 1) hT
        rw [show laplacian w x = _ from cartesian_laplacian_scalar_comp (hreg x hx hp)
          (fun s => (hT.differentiable (by decide) s).hasDerivAt) ((hcder.differentiable (by decide) (v x)).hasDerivAt)]
        exact add_nonneg (mul_nonneg (hd _).2 (sq_nonneg _)) (mul_nonneg (hd _).1 (hsub x hx hp))
      · rw [cartesian_laplacian_congr_near (hint hx hp),cartesian_laplacian_constant]
    have hvac := hfar.eventually (Iio_mem_nhds hε)
    obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp hvac))
    have htr := hbound hwc hwr hws (fun x hx => (happ _ (hpos x hx)).1) hwsub
      ⟨R,fun x hx hbig => hz _ (le_of_lt (hR ‖x‖ hbig x rfl (subset_closure hx)))⟩
    have hwi : Integrable w ν := A.integrable_vacuum_trace ho hb hwc
    have hwall := integral_mono_ae hwi hvi (A.carried.mono (fun x hx => (happ _ (hpos x (hΓ x hx))).2.1))
    calc
      _ ≤ ∫ x in S, w x+2*ε := by
        apply setIntegral_mono_on (localInt hv) (localInt (hwc.add continuousOn_const)) hS
        exact fun x hx => (happ _ (hpos x (subset_closure hx.2))).2.2
      _ = (∫ x in S, w x)+volume.real S*(2*ε) := by
        rw [integral_add (localInt hwc) (localInt (continuousOn_const (c := 2*ε))),setIntegral_const,smul_eq_mul]
      _ ≤ _ := add_le_add (htr.trans (mul_le_mul_of_nonneg_left hwall hM.le)) le_rfl
  have ht : Tendsto (fun ε : ℝ => M*(∫ x, v x ∂ν)+volume.real S*(2*ε)) (𝓝[>] 0) (𝓝 (M*∫ x, v x ∂ν)) := by
    have hc : Continuous (fun ε : ℝ => M*(∫ x, v x ∂ν)+volume.real S*(2*ε)) := by fun_prop
    simpa only [mul_zero,add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun ε h => hε h))

/-- On each compact part of the vacuum, all real powers of a classical
harmonic extension from exponent one upwards are controlled by the same
geometric constant times the corresponding boundary integral. -/
theorem ConductorWallArea.harmonic_power_mass {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {b : E 5 → ℝ} (H : ClassicalDirichletProfile G b) {q : ℝ}, 1 ≤ q →
      (∫ x in K ∩ (closure G)ᶜ, |H.value x|^q) ≤ M*∫ x, |b x|^q ∂(A.measure : Measure (E 5)) := by
  obtain ⟨M,hM,h⟩ := A.decaying_subharmonic_mass ho hb hn hK
  refine ⟨M,hM,?_⟩
  intro b H q hq
  let D := (closure G)ᶜ
  let v (x : E 5) := |H.value x|^q
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hc : Continuous (fun s : ℝ => |s|^q) := (Real.continuous_rpow_const hq'.le).comp continuous_abs
  have hh : ContinuousOn v (closure D) := hc.comp_continuousOn H.harmonic.continuous
  have ne {x : E 5} (hx : 0 < v x) : H.value x ≠ 0 := by
    intro hn
    change 0 < |H.value x|^q at hx
    simp [hn,Real.zero_rpow hq'.ne'] at hx
  have comp {u : E 5 → ℝ} {x : E 5} (hu : ContDiffAt ℝ 2 u x) (hn : u x ≠ 0) :
      ContDiffAt ℝ 2 (fun y => |u y|^q) x := (hu.abs hn).rpow_const_of_ne (abs_ne_zero.mpr hn)
  have hr (x : E 5) (hx : x ∈ D) (hp : 0 < v x) : ContDiffAt ℝ 2 v x := comp (H.harmonic.regular x hx) (ne hp)
  have hs (x : E 5) (hx : x ∈ frontier G) (hp : 0 < v x) : SmoothSideAt 2 v (closure D) x := by
    obtain ⟨F,hF,he⟩ := H.regularAtWall x hx
    have hy : x ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ hx)
    refine ⟨fun y => |F y|^q,comp hF ((he.self_of_nhdsWithin hy).symm ▸ ne hp),he.fun_comp (fun s : ℝ => |s|^q)⟩
  have hl (x : E 5) (hx : x ∈ D) (hp : 0 < v x) : 0 ≤ laplacian v x := by
    have hn := ne hp
    have hH := H.harmonic.regular x hx
    let f (y : E 5) := |H.value y|
    have hf : ContDiffAt ℝ 2 f x := hH.abs hn
    have hfpos : 0 < f x := abs_pos.mpr hn
    have hfΔ : laplacian f x = 0 := by
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have he : f =ᶠ[𝓝 x] fun y => (-1:ℝ)*H.value y := (hH.continuousAt.eventually (Iio_mem_nhds hneg)).mono (fun y hy => by simp [f,abs_of_neg hy])
        rw [cartesian_laplacian_congr_near he,cartesian_laplacian_const_mul hH,H.harmonic.harmonic x hx,mul_zero]
      · have he : f =ᶠ[𝓝 x] H.value := (hH.continuousAt.eventually (Ioi_mem_nhds hpos)).mono (fun _ hy => abs_of_pos hy)
        exact (cartesian_laplacian_congr_near he).trans (H.harmonic.harmonic x hx)
    change 0 ≤ laplacian ((fun s : ℝ => s^q) ∘ f) x
    rw [cartesian_laplacian_scalar_comp hf (q := fun s : ℝ => q*s^(q-1))
      (fun _ => Real.hasDerivAt_rpow_const (Or.inr hq))
      ((Real.hasDerivAt_rpow_const (p := q-1) (Or.inl hfpos.ne')).const_mul q),hfΔ,mul_zero,add_zero]
    exact mul_nonneg (mul_nonneg hq'.le (mul_nonneg (sub_nonneg.mpr hq) (Real.rpow_nonneg hfpos.le _))) (sq_nonneg _)
  have ht : Tendsto v (vacuumInfinity D) (𝓝 0) := by
    change Tendsto ((fun s : ℝ => |s|^q) ∘ H.value) (vacuumInfinity (closure G)ᶜ) (𝓝 0)
    simpa only [abs_zero,Real.zero_rpow hq'.ne'] using (hc.tendsto 0).comp H.harmonic.infinity
  have hwall : (fun x => v x) =ᵐ[(A.measure : Measure (E 5))] fun x => |b x|^q :=
    A.carried.mono (fun x hx => congrArg (fun s : ℝ => |s|^q) (H.harmonic.boundary x ((smooth_vacuum_frontier ho hw).symm ▸ hx)))
  exact (h hh hr hs (fun x _ => Real.rpow_nonneg (abs_nonneg _) _) hl ht).trans_eq (congrArg (M * ·) (integral_congr_ae hwall))

/-- For conjugate exponents the boundary pairing of the normal forcing
of a compact field is bounded by its vacuum volume source and the test's
boundary norm. The constant depends only on the geometry and the fixed
compact set, uniformly over the exponents. -/
theorem ConductorWallArea.poisson_source_pair_bound {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ}, p.HolderConjugate q →
      ∀ {b F : E 5 → ℝ} (_H : ClassicalDirichletProfile G b) (L : ClassicalDirichletProfile G F),
      ContDiff ℝ 2 F → HasCompactSupport F → (∀ x ∈ (closure G)ᶜ, x ∉ K → laplacian F x = 0) →
      (∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) →
      |∫ x, b x*(fderiv ℝ F x (A.normal x)-L.normalDerivative A ho hb x) ∂(A.measure : Measure (E 5))| ≤
        C*(∫ x, |b x|^q ∂(A.measure : Measure (E 5)))^(1/q)*(∫ x in K ∩ (closure G)ᶜ, |laplacian F x|^p)^(1/p) := by
  obtain ⟨M,hM,hpower⟩ := A.harmonic_power_mass ho hb hn hK
  let C := max 1 M
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,hC,?_⟩
  intro p q hpq b F H L hF hk hsupp hreg
  let D := (closure G)ᶜ
  let S := K ∩ D
  let ν : Measure (E 5) := A.measure
  let J := laplacian F
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have hS : MeasurableSet S := hK.measurableSet.inter hD.measurableSet
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono (show S ⊆ K from inter_subset_left)).trans_lt (hK.measure_lt_top (μ := volume))).ne
  have localLp {f : E 5 → ℝ} (hf : ContinuousOn f (closure D)) (e : ℝ) : MemLp f (ENNReal.ofReal e) (volume.restrict S) := by
    have hSS : S ⊆ closure D := fun _ hx => subset_closure hx.2
    obtain ⟨a,ha⟩ := (hK.inter_right (isClosed_closure (s := D))).exists_bound_of_continuousOn (hf.mono inter_subset_right)
    exact MemLp.of_bound ((hf.mono hSS).aestronglyMeasurable hS) a (ae_restrict_of_forall_mem hS (fun x hx => ha x ⟨hx.1,subset_closure hx.2⟩))
  have hJ : Continuous J := continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt hF.contDiffAt)
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict S) hpq.symm
    (f := fun x => |H.value x|) (g := fun x => |J x|) (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun _ => abs_nonneg _))
    (localLp H.harmonic.continuous.abs q) (localLp hJ.abs.continuousOn p)
  have he := (A.poisson_source_pair ho hb H L hF hk hreg).2
  have hcap : (∫ x in D, H.value x*J x) = ∫ x in S, H.value x*J x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_right
    intro x hx
    rw [show J x = 0 from hsupp x hx.1 (fun hh => hx.2 ⟨hh,hx.1⟩),mul_zero]
  have hnon : 0 ≤ ∫ x, |b x|^q ∂ν := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hp := hpower H hpq.symm.lt.le
  have hpow : (∫ x in S, |H.value x|^q)^(1/q) ≤ C*(∫ x, |b x|^q ∂ν)^(1/q) := calc
    _ ≤ (C*(∫ x, |b x|^q ∂ν))^(1/q) := Real.rpow_le_rpow
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) (hp.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hnon)) hpq.symm.one_div_nonneg
    _ = C^(1/q)*(∫ x, |b x|^q ∂ν)^(1/q) := Real.mul_rpow (zero_le_one.trans hC) hnon
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hC ((div_le_one hpq.symm.pos).mpr hpq.symm.lt.le)) (Real.rpow_nonneg hnon _)
  rw [he,abs_neg,hcap]
  calc
    _ ≤ ∫ x in S, |H.value x| * |J x| := by
      simpa only [Real.norm_eq_abs,abs_mul] using (norm_integral_le_integral_norm (μ := volume.restrict S) (fun x => H.value x*J x))
    _ ≤ _ := hi.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))

end Cowling
