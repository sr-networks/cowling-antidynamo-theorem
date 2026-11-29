module

public import Cowling.ClassicalGaussGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A function has a one-sided smooth representative near a point when
it agrees on that side, up to its boundary, with a locally smooth function. -/
def SmoothSideAt {n : ℕ} (k : ℕ) (H : E n → ℝ) (S : Set (E n)) (x : E n) : Prop :=
  ∃ F : E n → ℝ, ContDiffAt ℝ k F x ∧ F =ᶠ[𝓝[S] x] H

/-- On a compact set of contact points, local one-sided extensions give a
single smooth ambient function agreeing in a relative neighborhood of each
point. Different contact patches may use different original extensions. -/
theorem compact_smooth_side_representative {n k : ℕ} {S K : Set (E n)} {H : E n → ℝ} (hK : IsCompact K)
    (h : ∀ x ∈ K, SmoothSideAt k H S x) :
    ∃ F : E n → ℝ, ContDiff ℝ k F ∧ ∀ x ∈ K, F =ᶠ[𝓝[S] x] H := by
  classical
  have local_data (x : K) : ∃ (O U : Set (E n)) (β F : E n → ℝ),
      IsOpen O ∧ x.val ∈ O ∧ IsOpen U ∧ ContDiff ℝ k β ∧ ContDiff ℝ k F ∧
      tsupport β ⊆ U ∧ (∀ y ∈ O, β y = 1) ∧ EqOn F H (U ∩ S) := by
    obtain ⟨f,hf,he⟩ := h x x.property
    obtain ⟨U,hU,hfU⟩ := hf.contDiffOn le_rfl (by simp)
    have he' := eventually_nhdsWithin_iff.mp he
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU he')
    let β : ContDiffBump x.val := ⟨r/8,r/4,by linarith,by linarith⟩
    let γ : ContDiffBump x.val := ⟨r/2,3*r/4,by linarith,by linarith⟩
    let F (y : E n) := γ y*f y
    have hF : ContDiff ℝ k F := contDiff_iff_contDiffAt.mpr (fun y => by
      by_cases hy : y ∈ tsupport (γ : E n → ℝ)
      · have hb : y ∈ ball x.val r := closedBall_subset_ball (by change 3*r/4 < r; linarith) (γ.tsupport_eq ▸ hy)
        have hnear : U ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hb) (fun z hz => (hs hz).1)
        exact γ.contDiffAt.mul (hfU.contDiffAt hnear)
      · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        change γ z*f z = 0
        rw [show γ z = 0 from hz,zero_mul])
    refine ⟨ball x.val (r/8),ball x.val (r/2),β,F,isOpen_ball,mem_ball_self (by linarith),isOpen_ball,β.contDiff,hF,
      fun y hy => closedBall_subset_ball (by change r/4 < r/2; linarith) (β.tsupport_eq ▸ hy),
      fun y hy => β.one_of_mem_closedBall (ball_subset_closedBall hy),?_⟩
    rintro y ⟨hy,hyS⟩
    change γ y*f y = H y
    rw [γ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
    exact (hs ((ball_subset_ball (half_le_self hr.le)) hy)).2 hyS
  choose O U β F hO hxO hU hβ hF hs hone he using local_data
  have hc : K ⊆ ⋃ i, O i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxO _⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover O hO hc
  have patch (A : Finset K) : ∃ g : E n → ℝ, ContDiff ℝ k g ∧
      ∀ x : E n, (∃ i ∈ A, x ∈ O i) → g =ᶠ[𝓝[S] x] H := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0,contDiff_const,by simp⟩
    | @insert i A _ ih =>
      obtain ⟨g,hg,hgS⟩ := ih
      refine ⟨fun y => (1-β i y)*g y+β i y*F i y,((contDiff_const.sub (hβ i)).mul hg).add ((hβ i).mul (hF i)),?_⟩
      rintro x ⟨j,hj,hx⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have hf : F j =ᶠ[𝓝[S] x] H := by
          have hxβ : x ∈ tsupport (β j) := subset_tsupport _ (by rw [Function.mem_support,hone j x hx]; norm_num)
          filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((hU j).mem_nhds (hs j hxβ))] with y hy hyU using he j ⟨hyU,hy⟩
        filter_upwards [hf,mem_nhdsWithin_of_mem_nhds ((hO j).mem_nhds hx)] with y hy hyO
        simp [hone j y hyO,hy]
      · have hg' := hgS x ⟨j,hj,hx⟩
        by_cases hxβ : x ∈ tsupport (β i)
        · filter_upwards [hg',self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((hU i).mem_nhds (hs i hxβ))] with y hy hyS hyU
          rw [hy,he i ⟨hyU,hyS⟩]; ring
        · filter_upwards [hg',(notMem_tsupport_iff_eventuallyEq.mp hxβ).filter_mono nhdsWithin_le_nhds] with y hy hzero
          simp [show β i y = 0 from hzero,hy]
  obtain ⟨F,hF,hEq⟩ := patch I
  refine ⟨F,hF,fun x hx => hEq x ?_⟩
  obtain ⟨i,hi,hiO⟩ := mem_iUnion₂.mp (hI hx)
  exact ⟨i,hi,hiO⟩

/-- For a compactly supported ambient vector field the integral of its
divergence on the entire space is zero. -/
theorem compact_cartesian_divergence {n : ℕ} {V : E n → E n} (hr : ContDiff ℝ 1 V) (hk : HasCompactSupport V) :
    HasCompactSupport (divergence V) ∧ ∫ x, divergence V x = 0 := by
  have hz {x : E n} (hx : x ∉ tsupport V) : divergence V x = 0 := by
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have hi (i : Fin n) : (fun y => V y i) =ᶠ[𝓝 x] fun _ => 0 := he.mono (fun z h => by simp [show V z = 0 from h])
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [spatialPartial]
    rw [(hi i).fderiv_eq,fderiv_const_apply]
    rfl
  have hs : HasCompactSupport (divergence V) := hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun x hx => by_contra fun h => hx (hz h)) (isClosed_tsupport _))
  obtain ⟨R,hR,hB⟩ := hk.isBounded.exists_pos_norm_le
  let β : ContDiffBump (0 : E n) := ⟨R+1,R+2,by linarith,by linarith⟩
  have he {x} (hx : x ∈ tsupport V) : (β : E n → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    have hb : x ∈ ball (0 : E n) (R+1) := by rw [mem_ball,dist_zero_right]; linarith only [hB x hx]
    filter_upwards [isOpen_ball.mem_nhds hb] with y hy using β.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hβ (x) : β x*divergence V x = divergence V x := by
    by_cases hx : x ∈ tsupport V
    · rw [show β x = 1 from (he hx).eq_of_nhds,one_mul]
    · simp [hz hx]
  have hgrad (x) : inner ℝ (gradient (β : E n → ℝ) x) (V x) = 0 := by
    by_cases hx : x ∈ tsupport V
    · have H : gradient (β : E n → ℝ) x = 0 := by
        apply (InnerProductSpace.toDual ℝ (E n)).injective
        rw [cartesian_gradient_dual,(he hx).fderiv_eq,fderiv_const_apply,map_zero]
      rw [H,inner_zero_left]
    · rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_right]
  have H := cartesian_divergence_pair (β.contDiff (n := 1)) β.hasCompactSupport hr
  simpa only [hβ,hgrad,integral_zero,neg_zero] using And.intro hs H

/-- The exterior flux has the opposite sign from the conductor flux on the
same wall. Compact support removes the boundary contribution at infinity. -/
theorem ConductorWallArea.exterior_gauss {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) {V : E n → E n} (hr : ContDiff ℝ 1 V) (hk : HasCompactSupport V) :
    -(∫ x in (closure G)ᶜ, divergence V x) = ∫ x, inner ℝ (A.normal x) (V x) ∂(A.measure : Measure (E n)) := by
  obtain ⟨hs,hzero⟩ := compact_cartesian_divergence hr hk
  have hn : ∀ᵐ x ∂(volume : Measure (E n)), x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero ho hw
  have he : Gᶜ =ᵐ[(volume : Measure (E n))] (closure G)ᶜ := by
    filter_upwards [hn] with x hx
    exact propext ⟨fun hg hcl => hx (ho.frontier_eq.symm ▸ ⟨hcl,hg⟩),fun hcl hg => hcl (subset_closure hg)⟩
  have h := integral_add_compl ho.measurableSet ((cartesian_divergence_continuous hr).integrable_of_hasCompactSupport (μ := volume) hs)
  rw [setIntegral_congr_set he,hzero] at h
  rw [←A.gauss V hr]
  linarith only [h]

end Cowling
