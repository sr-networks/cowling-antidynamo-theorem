module

public import Cowling.ClassicalVacuumSurface
public import Mathlib.Topology.Algebra.Indicator

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- This scalar truncation kills a neighborhood of zero. Its derivative
lies between zero and one and equals one outside twice that neighborhood. -/
theorem vacuum_zero_truncation {a : ℝ} (ha : 0 < a) :
    ∃ T c : ℝ → ℝ, ContDiff ℝ 1 T ∧ (∀ s, HasDerivAt T (c s) s) ∧
      (∀ s, |s| ≤ a → T s = 0) ∧ (∀ s, 0 ≤ c s ∧ c s ≤ 1) ∧ (∀ s, 2*a ≤ |s| → c s = 1) := by
  let c (s : ℝ) := Real.smoothTransition (|s|/a-1)
  have hc : Continuous c := Real.smoothTransition.continuous.comp (continuous_abs.div_const a |>.sub continuous_const)
  let T (s : ℝ) := ∫ y in (0:ℝ)..s, c y
  have hT (s) : HasDerivAt T (c s) s := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨T,c,contDiff_one_iff_deriv.mpr ⟨fun s => (hT s).differentiableAt,
    (show deriv T = c from funext (fun s => (hT s).deriv)).symm ▸ hc⟩,hT,?_,
    fun s => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  · intro s hs
    change (∫ y in (0:ℝ)..s, c y) = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => ?_),intervalIntegral.integral_zero]
    apply Real.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr ((div_le_one ha).mpr _)
    have hy' := mem_uIcc.mp hy
    apply abs_le.mpr
    rcases hy' with h|h
    · exact ⟨(neg_nonpos.mpr ha.le).trans h.1,h.2.trans (abs_le.mp hs).2⟩
    · exact ⟨(abs_le.mp hs).1.trans h.1,h.2.trans ha.le⟩
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    have hd : 2 ≤ |s|/a := (le_div_iff₀ ha).mpr hs
    linarith

/-- A classical datum correction extends by zero through every vacuum wall.
Removing a neighborhood of its zero level gives an actual compact test
strictly inside the vacuum, even when the vacuum region is unbounded. -/
theorem VacuumHarmonicExtension.truncated_test {D : TopologicalSpace.Opens (E 5)} {f : VacuumEnergyTest ⊤}
    {H : E 5 → ℝ} (h : VacuumHarmonicExtension (D : Set (E 5)) f H) {a : ℝ} (ha : 0 < a) :
    ∃ (φ : VacuumEnergyTest D) (c : ℝ → ℝ), (∀ s, 0 ≤ c s ∧ c s ≤ 1) ∧
      (∀ s, 2*a ≤ |s| → c s = 1) ∧ ∀ x ∈ D,
      gradient φ x = c (f x-H x) • (gradient f x-gradient H x) := by
  classical
  obtain ⟨T,c,hT,hTc,hzero,hc,hone⟩ := vacuum_zero_truncation ha
  let u := (D : Set (E 5)).indicator (fun x => f x-H x)
  have hu : Continuous u := continuous_indicator (fun x hx => sub_eq_zero.mpr (h.boundary x hx).symm)
    (f.continuous.continuousOn.sub h.continuous)
  let φ := T ∘ u
  have hnear {x : E 5} (hx : x ∈ D) : u =ᶠ[𝓝 x] fun y => f y-H y := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy _
  have haway {x : E 5} (hx : x ∉ D) : φ =ᶠ[𝓝 x] fun _ => 0 := by
    have hz : u x = 0 := indicator_of_notMem hx _
    have he : |u x| < a := by rw [hz,abs_zero]; exact ha
    filter_upwards [hu.abs.continuousAt (Iio_mem_nhds he)] with y hy using hzero _ (le_of_lt hy)
  have hφ : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.mpr (fun x => by
    by_cases hx : x ∈ D
    · exact (hT.contDiffAt.comp x ((f.contDiff.contDiffAt.sub ((h.regular x hx).of_le (by decide))).congr_of_eventuallyEq (hnear hx)))
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (haway hx))
  have hsup : tsupport φ ⊆ D := fun x hx => by_contra fun hD => (notMem_tsupport_iff_eventuallyEq.mpr (haway hD)) hx
  obtain ⟨R,_,hR⟩ := f.hasCompactSupport.isBounded.exists_pos_norm_le
  have hsmall := (h.infinity.abs).eventually (Iio_mem_nhds (show |(0:ℝ)| < a by rwa [abs_zero]))
  change ∀ᶠ x in comap (fun y : E 5 => ‖y‖) atTop ⊓ 𝓟 (closure (D : Set (E 5))), |H x| < a at hsmall
  obtain ⟨S,hS⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp hsmall))
  have hcomp : HasCompactSupport φ := (isCompact_closedBall (0 : E 5) (max R S)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x hx => by
      rw [mem_closedBall,dist_zero_right]
      by_contra! hbig
      have hxf : x ∉ tsupport (f : E 5 → ℝ) := fun hx => ((hR x hx).trans (le_max_left ..)).not_gt hbig
      apply hx
      by_cases hD : x ∈ D
      · change T (u x) = 0
        apply hzero
        rw [(hnear hD).eq_of_nhds,image_eq_zero_of_notMem_tsupport hxf,zero_sub,abs_neg]
        exact (hS ‖x‖ ((le_max_right R S).trans hbig.le) x rfl (subset_closure hD)).le
      · exact (haway hD).eq_of_nhds) isClosed_closedBall)
  let test : VacuumEnergyTest D := ⟨φ,hφ,hcomp,hsup⟩
  refine ⟨test,c,hc,hone,fun x hx => ?_⟩
  apply (InnerProductSpace.toDual ℝ (E 5)).injective
  rw [map_smul,map_sub,cartesian_gradient_dual,cartesian_gradient_dual,cartesian_gradient_dual]
  have hu' := (((f.contDiff.differentiable (by decide) x).hasFDerivAt).sub
    ((h.regular x hx).differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq (hnear hx)
  change fderiv ℝ (T ∘ u) x = _
  rw [←(hnear hx).eq_of_nhds]
  exact ((hTc (u x)).comp_hasFDerivAt x hu').fderiv

/-- The classical gradient of a function continuously differentiable on an
open set vanishes almost everywhere on its zero level in that set. -/
theorem open_gradient_zero_on_level {n : ℕ} {D : Set (E n)} (ho : IsOpen D) {w : E n → ℝ}
    (hc : ∀ x ∈ D, ContDiffAt ℝ 1 w x) : ∀ᵐ x ∂volume, x ∈ D → w x = 0 → gradient w x = 0 := by
  let S := {x | x ∈ D ∧ w x = 0 ∧ fderiv ℝ w x ≠ 0}
  have hnull : volume S = 0 := by
    apply measure_null_of_locally_null
    intro x hx
    obtain ⟨r,hr,hl⟩ := null_near_regular_level ((hc x hx.1).hasStrictFDerivAt (by decide)) hx.2.2
    let W := ball x r ∩ (D ∩ w ⁻¹' {0})
    have hD : ContinuousOn w D := fun y hy => (hc y hy).continuousAt.continuousWithinAt
    obtain ⟨Z,hZ,heq⟩ := continuousOn_iff_isClosed.mp hD {0} isClosed_singleton
    have hW : MeasurableSet W := by
      dsimp only [W]
      rw [inter_comm D,heq]
      exact isOpen_ball.measurableSet.inter (hZ.measurableSet.inter ho.measurableSet)
    refine ⟨W,mem_of_superset (inter_mem_nhdsWithin S (ball_mem_nhds x hr)) (fun y hy => ?_),hl W hW inter_subset_left (fun y hy => hy.2.2)⟩
    exact ⟨hy.2,hy.1.1,hy.1.2.1⟩
  have hn : ∀ᵐ x ∂volume, x ∉ S := by simpa [ae_iff] using hnull
  filter_upwards [hn] with x hx hD hz
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  rw [cartesian_gradient_dual,map_zero]
  by_contra hne
  exact hx ⟨hD,hz,hne⟩

/-- Harmonicity in the classical vacuum equation implies the weak Dirichlet
identity for every test supported strictly inside that vacuum. The proof
uses only smoothness on a neighborhood of the compact support. -/
theorem VacuumHarmonicExtension.interior_pair {D : TopologicalSpace.Opens (E 5)} {f H : E 5 → ℝ}
    (h : VacuumHarmonicExtension (D : Set (E 5)) f H) (φ : VacuumEnergyTest D) :
    Integrable (fun x => inner ℝ (gradient H x) (gradient φ x)) volume ∧
      (∫ x, inner ℝ (gradient H x) (gradient φ x)) = 0 := by
  obtain ⟨F,hF,he⟩ := compact_smooth_side_representative (S := univ) φ.hasCompactSupport
    (fun x hx => ⟨H,h.regular x (φ.tsupport_subset hx),EventuallyEq.rfl⟩)
  simp only [nhdsWithin_univ] at he
  have hg : Continuous (gradient (φ : E 5 → ℝ)) := (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => (φ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const))
  have hk : HasCompactSupport (gradient (φ : E 5 → ℝ)) := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by_contra fun he => hx ((InnerProductSpace.toDual ℝ (E 5)).injective (by
      rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ he,map_zero]))) (isClosed_tsupport _))
  have hpair (x) : inner ℝ (gradient H x) (gradient φ x) = inner ℝ (gradient φ x) (gradient F x) := by
    rw [real_inner_comm]
    by_cases hx : x ∈ tsupport (φ : E 5 → ℝ)
    · have heq : gradient F x = gradient H x := (InnerProductSpace.toDual ℝ (E 5)).injective (by
        rw [cartesian_gradient_dual,cartesian_gradient_dual,(he x hx).fderiv_eq])
      rw [heq]
    · have hz : gradient φ x = 0 := (InnerProductSpace.toDual ℝ (E 5)).injective (by
        rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ hx,map_zero])
      simp only [hz,inner_zero_left]
  have hint : Integrable (fun x => inner ℝ (gradient φ x) (gradient F x)) volume :=
    (hg.inner (cartesian_gradient_c1 hF).continuous).integrable_of_hasCompactSupport (hk.of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun he => hx (by
        change inner ℝ (gradient φ x) (gradient F x) = 0
        rw [image_eq_zero_of_notMem_tsupport he,inner_zero_left])) (isClosed_tsupport _)))
  have Hpair := cartesian_divergence_pair φ.contDiff φ.hasCompactSupport (cartesian_gradient_c1 hF)
  have hz (x : E 5) : φ x * divergence (gradient F) x = 0 := by
    by_cases hx : x ∈ tsupport (φ : E 5 → ℝ)
    · change φ x * laplacian F x = 0
      rw [cartesian_laplacian_congr_near (he x hx),h.harmonic x (φ.tsupport_subset hx),mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  simp only [hz,integral_zero,zero_eq_neg] at Hpair
  exact ⟨by simpa only [hpair] using hint,by simpa only [hpair] using Hpair⟩

end Cowling
