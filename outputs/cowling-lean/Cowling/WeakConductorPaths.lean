module
public import Cowling.WeakRotationTraces

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace Cowling.Weak

/-- Near a regular boundary point, two short segments in the conductor join
any two interior points. Their total length is bounded by their separation
times a constant depending only on the local defining function. -/
theorem smooth_side_segments {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G) (x : closure G) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y ∈ G ∩ ball x.val r, ∀ z ∈ G ∩ ball x.val r,
      ∃ p : E n, segment ℝ y p ⊆ G ∧ segment ℝ z p ⊆ G ∧
        dist y p + dist z p ≤ C * dist y z := by
  by_cases hx : x.val ∈ G
  · obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho _ hx
    refine ⟨r,1,hr,zero_le_one,fun y hy z hz => ⟨z,((convex_ball _ _).segment_subset hy.2 hz.2).trans hball,?_,by simp⟩⟩
    simpa using (singleton_subset_iff.mpr hz.1 : ({z} : Set (E n)) ⊆ G)
  have hfr : x.val ∈ frontier G := ho.frontier_eq.symm ▸ ⟨x.property,hx⟩
  obtain ⟨U,hU,hxU,f,hf,_,hA,hside⟩ := hw _ hfr
  let A := fderiv ℝ f x.val
  obtain ⟨w,hw⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  let v := (-(‖A‖+2)/(A w)) • w
  have hv : A v = -(‖A‖+2) := by simp [v,map_smul,hw]
  let e := 1/(‖v‖+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hstrict : HasStrictFDerivAt f A x.val := ((hf.contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt (by simp))
  obtain ⟨s,hs,hlin⟩ := Metric.eventually_nhds_iff.mp (hstrict.isLittleO.def he)
  obtain ⟨u,hu,hUball⟩ := Metric.isOpen_iff.mp hU _ hxU
  let b := min s u
  have hb : 0 < b := lt_min hs hu
  let r := b/(2*‖v‖+2)
  have hr : 0 < r := div_pos hb (by positivity)
  have hr' : r*(2*‖v‖+2) = b := div_mul_cancel₀ _ (by positivity)
  have hrb : r < b := by nlinarith only [hr',hr,mul_nonneg hr.le (norm_nonneg v)]
  refine ⟨r,2*‖v‖+1,hr,by positivity,?_⟩
  intro y hy z hz
  let d := dist y z
  have hd : 0 ≤ d := dist_nonneg
  have hyr : dist y x.val < r := hy.2
  have hzr : dist z x.val < r := hz.2
  have hd2 : d < 2*r := by dsimp [d]; linarith only [dist_triangle_right y z x.val,hyr,hzr]
  let p := y+d • v
  have hpy : p-y = d • v := by dsimp [p]; abel
  have hpz : p-z = (y-z)+d • v := by dsimp [p]; abel
  have hny : ‖p-y‖ = d*‖v‖ := by rw [hpy,norm_smul,Real.norm_of_nonneg hd]
  have hnz : ‖p-z‖ ≤ d*(‖v‖+1) := by
    rw [hpz]
    have h := norm_add_le (y-z) (d • v)
    rw [← dist_eq_norm,norm_smul,Real.norm_of_nonneg hd] at h
    linarith only [h,show dist y z = d from rfl,show d*(‖v‖+1) = d*‖v‖+d by ring]
  have hpb : p ∈ ball x.val b := by
    rw [mem_ball]
    have h := dist_triangle p y x.val
    rw [dist_eq_norm p y,hny] at h
    nlinarith only [h,hyr,hr',hr,mul_le_mul_of_nonneg_right hd2.le (norm_nonneg v)]
  have heq : e*(‖v‖+1) = 1 := div_mul_cancel₀ _ (by positivity)
  have inward (a : E n) (ha : a ∈ G ∩ ball x.val r)
      (hdirection : A (p-a)+e*‖p-a‖ ≤ 0) : segment ℝ a p ⊆ G := by
    have hab : a ∈ ball x.val b := ball_subset_ball hrb.le ha.2
    have hc := (convex_ball x.val b).segment_subset hab hpb
    intro t ht
    have htb := hc ht
    have hestimate := hlin (show dist (t,a) (x.val,x.val) < s by
      rw [Prod.dist_eq]; exact max_lt (lt_of_lt_of_le htb (min_le_left _ _)) (lt_of_lt_of_le hab (min_le_left _ _)))
    change ‖f t - f a - A (t-a)‖ ≤ e*‖t-a‖ at hestimate
    rw [Real.norm_eq_abs] at hestimate
    obtain ⟨l,hl,ht'⟩ := segment_eq_image' ℝ a p ▸ ht
    have hta : t-a = l • (p-a) := by rw [←ht']; exact add_sub_cancel_left _ _
    rw [hta,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg hl.1] at hestimate
    apply (hside _ (hUball ((ball_subset_ball (min_le_right _ _)) htb))).mpr
    have hfa := (hside a (hUball ((ball_subset_ball (min_le_right _ _)) hab))).mp ha.1
    nlinarith only [(abs_le.mp hestimate).2,mul_nonneg hl.1 (neg_nonneg.mpr hdirection),hfa]
  have hnorm : A (y-z) ≤ ‖A‖*d := (le_abs_self _).trans (A.le_opNorm (y-z))
  refine ⟨p,inward y hy ?_,inward z hz ?_,?_⟩
  · rw [hny,hpy,map_smul,smul_eq_mul,hv]
    nlinarith only [hd,mul_nonneg hd (norm_nonneg A),mul_nonneg hd he.le,congrArg (d*·) heq]
  · have hlinz : A (p-z) = A (y-z)+d*(-(‖A‖+2)) := by rw [hpz,map_add,map_smul,smul_eq_mul,hv]
    rw [hlinz]
    nlinarith only [hnorm,mul_le_mul_of_nonneg_left hnz he.le,congrArg (d*·) heq,hd]
  · rw [dist_comm y p,dist_comm z p,dist_eq_norm,dist_eq_norm,hny]
    change _ ≤ (2*‖v‖+1)*d
    linarith only [hnz,show (2*‖v‖+1)*d = d*‖v‖+d*(‖v‖+1) by ring]

/-- The compact conductor closure gives uniform constants in the two-segment
path estimate for all sufficiently close interior points. -/
theorem smooth_short_segments {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    (hb : Bornology.IsBounded G) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ G, ∀ z ∈ G, dist y z < δ →
      ∃ p : E n, segment ℝ y p ⊆ G ∧ segment ℝ z p ⊆ G ∧
        dist y p + dist z p ≤ C * dist y z := by
  classical
  choose r C hr hC hp using smooth_side_segments ho hw
  let U := fun x : closure G => ball x.val (r x)
  have hcover : closure G ⊆ ⋃ i, U i := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  have hcompact := hb.isCompact_closure
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  have hs' : closure G ⊆ ⋃ i : (s : Set (closure G)), U i.val := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨δ,hδ,hδs⟩ := lebesgue_number_lemma_of_metric hcompact (fun i : (s : Set (closure G)) => (isOpen_ball : IsOpen (U i.val))) hs'
  refine ⟨δ,∑ i ∈ s, C i,hδ,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro y hy z hz hdist
  obtain ⟨i,hi⟩ := hδs y (subset_closure hy)
  obtain ⟨p,hp1,hp2,hlen⟩ := hp i.val y ⟨hy,hi (mem_ball_self hδ)⟩ z ⟨hz,hi (by rwa [mem_ball,dist_comm])⟩
  exact ⟨p,hp1,hp2,hlen.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j (_ : j ∈ s) => hC j) i.property) dist_nonneg)⟩

/-- The physical conductor admits short connecting segments locally. -/
theorem regular_side_segments {G : Set (E 3)} (geo : Geometry G) (x : closure G) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y ∈ G ∩ ball x.val r, ∀ z ∈ G ∩ ball x.val r,
      ∃ p : E 3, segment ℝ y p ⊆ G ∧ segment ℝ z p ⊆ G ∧
        dist y p + dist z p ≤ C * dist y z := smooth_side_segments geo.isOpen geo.physicalBoundary x

/-- The physical conductor has uniform path constants for nearby interior points. -/
theorem geometry_short_segments {G : Set (E 3)} (geo : Geometry G) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ G, ∀ z ∈ G, dist y z < δ →
      ∃ p : E 3, segment ℝ y p ⊆ G ∧ segment ℝ z p ⊆ G ∧
        dist y p + dist z p ≤ C * dist y z := smooth_short_segments geo.isOpen geo.physicalBoundary geo.bounded

end Cowling.Weak
