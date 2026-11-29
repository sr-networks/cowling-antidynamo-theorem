module

public import Cowling.ClassicalCavityPeriod

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace Cowling
open Weak

/-- A regular planar domain admits a ball of interior points visible from
every point on the interior side of a sufficiently small wall patch. All
segments to this ball stay in the same domain. -/
theorem cavity_visible_ball {D : Set (E 2)} (ho : IsOpen D) (hw : SmoothBoundary D)
    {x : E 2} (hx : x ∈ closure D) :
    ∃ r > 0, ∃ p : E 2, ∃ ε > 0, ball p ε ⊆ D ∧
      ∀ y ∈ D ∩ ball x r, ∀ z ∈ ball p ε, segment ℝ y z ⊆ D := by
  by_cases hin : x ∈ D
  · obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho x hin
    exact ⟨r,hr,x,r,hr,hball,fun _ hy _ hz => ((convex_ball x r).segment_subset hy.2 hz).trans hball⟩
  obtain ⟨U,hU,hxU,f,hf,_,hA,hside⟩ := hw x (ho.frontier_eq.symm ▸ ⟨hx,hin⟩)
  let A := fderiv ℝ f x
  obtain ⟨w,hw'⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  let v := (-(2*‖A‖+2)/(A w)) • w
  have hv : A v = -(2*‖A‖+2) := by simp [v,map_smul,hw']
  let e := (‖v‖+2)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  have heq : e*(‖v‖+2) = 1 := inv_mul_cancel₀ (by positivity)
  have hstrict : HasStrictFDerivAt f A x := (hf.contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt (by simp)
  obtain ⟨s,hs,hlin⟩ := Metric.eventually_nhds_iff.mp (hstrict.isLittleO.def he)
  obtain ⟨u,hu,hUb⟩ := Metric.isOpen_iff.mp hU _ hxU
  let b := min s u
  let r := b/(‖v‖+2)
  let p := x+r • v
  have hb : 0 < b := lt_min hs hu
  have hr : 0 < r := div_pos hb (by positivity)
  have hsize : r*(‖v‖+2) = b := div_mul_cancel₀ _ (by positivity)
  have hrb : r < b := by nlinarith only [hsize,hr,mul_nonneg hr.le (norm_nonneg v)]
  have hpx : dist p x = r*‖v‖ := by simp [dist_eq_norm,p,norm_smul,abs_of_pos hr]
  have inward (y) (hy : y ∈ D ∩ ball x r) (z) (hz : z ∈ ball p r) : segment ℝ y z ⊆ D := by
    have hyb : y ∈ ball x b := ball_subset_ball hrb.le hy.2
    have hzb : z ∈ ball x b := by
      change dist z x < b
      linarith only [dist_triangle z p x,hpx,(show dist z p < r from hz),hsize,hr,
        show r*(‖v‖+2)=r*‖v‖+2*r by ring]
    let a := (z-p)+(x-y)
    have hza : z-y = a+r • v := by dsimp [a,p]; abel
    have ha : ‖a‖ ≤ 2*r := by
      dsimp [a]
      have h := norm_add_le (z-p) (x-y)
      rw [←dist_eq_norm,←dist_eq_norm,dist_comm x y] at h
      linarith only [h,(show dist z p < r from hz),(show dist y x < r from hy.2)]
    have hAz : A (z-y) ≤ 2*r*‖A‖-r*(2*‖A‖+2) := by
      rw [hza,map_add,map_smul,smul_eq_mul,hv]
      have ha' := (le_abs_self (A a)).trans ((A.le_opNorm a).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg A)))
      linarith only [ha',show ‖A‖*(2*r)=2*r*‖A‖ by ring]
    have hn : ‖z-y‖ ≤ r*(‖v‖+2) := by
      rw [hza]
      have h := norm_add_le a (r • v)
      rw [norm_smul,Real.norm_of_nonneg hr.le] at h
      linarith only [h,ha,show r*(‖v‖+2)=r*‖v‖+2*r by ring]
    have hneg : A (z-y)+e*‖z-y‖ ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hn he.le
      nlinarith only [h,hAz,congrArg (r*·) heq,hr]
    intro q hq
    have hqb := (convex_ball x b).segment_subset hyb hzb hq
    have hqU := hUb (ball_subset_ball (min_le_right s u) hqb)
    have hyU := hUb (ball_subset_ball (min_le_right s u) hyb)
    apply (hside q hqU).2
    have h := hlin (show dist (q,y) (x,x) < s by
      rw [Prod.dist_eq]; exact max_lt ((show dist q x < b from hqb).trans_le (min_le_left ..))
        ((show dist y x < b from hyb).trans_le (min_le_left ..)))
    change ‖f q-f y-A (q-y)‖ ≤ e*‖q-y‖ at h
    obtain ⟨l,hl,hlq⟩ := segment_eq_image' ℝ y z ▸ hq
    have heq' : q-y = l • (z-y) := by rw [←hlq]; exact add_sub_cancel_left _ _
    rw [heq',map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg hl.1,Real.norm_eq_abs] at h
    nlinarith only [(abs_le.mp h).2,mul_nonneg hl.1 (neg_nonneg.mpr hneg),(hside y hyU).1 hy.1]
  obtain ⟨y,hy,hyD⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds _ hr)
  exact ⟨r,hr,p,r,hr,fun z hz => inward y ⟨hyD,hy⟩ z hz (right_mem_segment ℝ y z),inward⟩

end Cowling
