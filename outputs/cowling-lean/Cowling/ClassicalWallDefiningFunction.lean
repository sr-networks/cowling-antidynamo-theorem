module

public import Cowling.ClassicalDiffusivityFlux
public import Cowling.ClassicalMeridianBoundary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Nonzero linear functionals with the same weak sign in every direction
are positive multiples of one another. -/
theorem wall_functionals_proportional {n : ℕ} {A B : E n →L[ℝ] ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hab : ∀ v, 0 ≤ A v*B v) : ∃ c : ℝ, 0 < c ∧ B = c • A := by
  obtain ⟨v,hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  let e := (A v)⁻¹ • v
  have he : A e = 1 := by simp [e,hv]
  let c := B e
  have hc : 0 ≤ c := by simpa only [he,one_mul] using hab e
  have hk {z : E n} (hz : A z = 0) : B z = 0 := by
    by_contra hn
    let t := (-c-1)/B z
    have h := hab (e+t • z)
    simp only [map_add,map_smul,smul_eq_mul,he,hz,mul_zero,add_zero,one_mul] at h
    have ht : t*B z = -c-1 := div_mul_cancel₀ _ hn
    change 0 ≤ c+t*B z at h
    linarith
  have heq : B = c • A := by
    ext z
    have h := hk (z := z-A z • e) (by simp [he])
    simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    simpa only [smul_apply,smul_eq_mul,c,mul_comm] using h
  refine ⟨c,lt_of_le_of_ne hc ?_,heq⟩
  rintro h
  exact hB (by simpa [←h] using heq)

/-- Two smooth defining functions for the same side of a regular wall give
the same outward unit normal at their common zero. -/
theorem wall_defining_normal_unique {n : ℕ} {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hf₀ : f x = 0) (hg₀ : g x = 0)
    (hF : fderiv ℝ f x ≠ 0) (hG : fderiv ℝ g x ≠ 0) (hs : ∀ᶠ y in 𝓝 x, f y < 0 ↔ g y < 0) :
    definingUnitNormal f x = definingUnitNormal g x := by
  have hprod (v : E n) : 0 ≤ fderiv ℝ f x v*fderiv ℝ g x v := by
    let L (t : ℝ) := x+t • v
    have hL : HasDerivAt L v 0 := by
      simpa only [L,Pi.add_def,zero_add,one_smul] using
        (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
    have h₀ : L 0 = x := by simp [L]
    exact sublevel_derivative_product (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h₀.symm)
      (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h₀.symm) (by simp [h₀,hf₀]) (by simp [h₀,hg₀])
      (hL.continuousAt.tendsto (h₀.symm ▸ hs))
  obtain ⟨c,hc,h⟩ := wall_functionals_proportional hF hG hprod
  have he : gradient g x = c • gradient f x := by
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    rw [map_smul,cartesian_gradient_dual,cartesian_gradient_dual,h]
  unfold definingUnitNormal
  rw [he,norm_smul,Real.norm_of_nonneg hc.le,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ hc.ne']

/-- Every regular local chart gives the physical unit normal selected by the
geometry, even when several charts cover the same wall point. -/
theorem smooth_wall_normal_eq {n : ℕ} {G U : Set (E n)} (hw : SmoothBoundary G) (x : ↥(frontier G))
    {f : E n → ℝ} (hU : IsOpen U) (hx : x.val ∈ U) (hf : DifferentiableAt ℝ f x.val) (hf₀ : f x = 0)
    (hd : fderiv ℝ f x.val ≠ 0) (hs : ∀ y ∈ U, y ∈ G ↔ f y < 0) :
    smoothWallNormal hw x = definingUnitNormal f x := by
  let V := Classical.choose (hw x x.property)
  let H := Classical.choose_spec (hw x x.property)
  let g := Classical.choose H.2.2
  have h := Classical.choose_spec H.2.2
  change definingUnitNormal g x.val = _
  apply wall_defining_normal_unique ((h.1.contDiffAt (H.1.mem_nhds H.2.1)).differentiableAt (by simp))
    hf h.2.1 hf₀ h.2.2.1 hd
  filter_upwards [H.1.mem_nhds H.2.1,hU.mem_nhds hx] with y hy hz
  exact (h.2.2.2 y hy).symm.trans (hs y hz)

theorem wall_defining_normal_derivative {n : ℕ} (f : E n → ℝ) (x : E n) :
    fderiv ℝ f x (definingUnitNormal f x) = ‖gradient f x‖ := by
  rw [←cartesian_gradient_dual]
  simp only [definingUnitNormal,map_smul,smul_eq_mul,InnerProductSpace.toDual_apply_apply,real_inner_self_eq_norm_sq]
  by_cases h : ‖gradient f x‖ = 0
  · simp [h]
  · rw [sq,inv_mul_cancel_left₀ h]

/-- A chart cutoff keeps the defining function smooth on the whole space
and preserves its strict outward derivative on a smaller open patch. -/
theorem smooth_wall_defining_patch {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    (x : ↥(frontier G)) : ∃ (O : Set (E n)) (F : E n → ℝ), IsOpen O ∧ x.val ∈ O ∧
    ContDiff ℝ ∞ F ∧ (∀ y ∈ G, F y ≤ 0) ∧ (∀ y ∈ Gᶜ, 0 ≤ F y) ∧
    (∀ y ∈ frontier G, F y = 0) ∧ ∀ y : ↥(frontier G), y.val ∈ O →
      0 < fderiv ℝ F y (smoothWallNormal hw y) := by
  obtain ⟨U,hU,hx,f,hf,_,hd,hside⟩ := hw x x.property
  have hdf := (hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv (by simp)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) (hdf.eventually_ne hd))
  let β : ContDiffBump x.val := ⟨r/4,r/2,by linarith,by linarith⟩
  have hβ {y} (hy : y ∈ tsupport (β : E n → ℝ)) : y ∈ U ∧ fderiv ℝ f y ≠ 0 := by
    have hmem : y ∈ closedBall x.val (r/2) := β.tsupport_eq ▸ hy
    exact hsub (closedBall_subset_ball (half_lt_self hr) hmem)
  let F (y : E n) := β y*f y
  have hzero {y} (hy : y ∉ tsupport (β : E n → ℝ)) : F =ᶠ[𝓝 y] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hy).mono (fun z hz => by simp [F,show β z = 0 from hz])
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr (fun y => by
    by_cases hy : y ∈ tsupport (β : E n → ℝ)
    · exact β.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hβ hy).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero hy))
  have hwall {y} (hy : y ∈ frontier G) (hyU : y ∈ U) : f y = 0 := by
    have hcl := frontier_subset_closure hy
    have hneg : 0 ≤ f y := le_of_not_gt (fun hn => (ho.frontier_eq ▸ hy).2 ((hside y hyU).mpr hn))
    apply le_antisymm _ hneg
    by_contra! hp
    have hnear : ∀ᶠ z in 𝓝 y, 0 < f z :=
      (hf.continuousOn.continuousAt (hU.mem_nhds hyU)).eventually (Ioi_mem_nhds hp)
    exact (mem_closure_iff_frequently.mp hcl) (by
      filter_upwards [hU.mem_nhds hyU,hnear] with z hz hp using fun hg => (not_lt_of_gt hp) ((hside z hz).mp hg))
  refine ⟨ball x.val (r/4),F,isOpen_ball,mem_ball_self (by linarith),hF,?_,?_,?_,?_⟩
  · intro y hy
    by_cases hyβ : y ∈ tsupport (β : E n → ℝ)
    · exact mul_nonpos_of_nonneg_of_nonpos β.nonneg ((hside y (hβ hyβ).1).mp hy).le
    · exact (hzero hyβ).eq_of_nhds.le
  · intro y hy
    by_cases hyβ : y ∈ tsupport (β : E n → ℝ)
    · exact mul_nonneg β.nonneg (le_of_not_gt (fun hn => hy ((hside y (hβ hyβ).1).mpr hn)))
    · exact (hzero hyβ).eq_of_nhds.ge
  · intro y hy
    by_cases hyβ : y ∈ tsupport (β : E n → ℝ)
    · simp [F,hwall hy (hβ hyβ).1]
    · exact (hzero hyβ).eq_of_nhds
  · intro y hy
    have he : F =ᶠ[𝓝 y.val] f := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp [F,β.one_of_mem_closedBall (ball_subset_closedBall hz)]
    have hyb : y.val ∈ ball x.val r := (ball_subset_ball (by linarith : r/4 ≤ r)) hy
    have h := hsub hyb
    rw [he.fderiv_eq,smooth_wall_normal_eq hw y hU h.1 ((hf.contDiffAt (hU.mem_nhds h.1)).differentiableAt (by simp))
      (hwall y.property h.1) h.2 hside,wall_defining_normal_derivative]
    exact norm_pos_iff.mpr (fun hz => h.2 (by rw [←cartesian_gradient_dual,hz,map_zero]))

/-- A global defining function is negative inside the conductor, vanishes
precisely at the wall, and has nonzero differential there. -/
structure RegularWallFunction {n : ℕ} (G : Set (E n)) where
  value : E n → ℝ
  smooth : ContDiff ℝ ∞ value
  inside : ∀ x, x ∈ G ↔ value x < 0
  wall : ∀ x, x ∈ frontier G ↔ value x = 0
  regular : ∀ x ∈ frontier G, fderiv ℝ value x ≠ 0

/-- Every bounded smooth conductor has a single global defining function
with the correct orientation on all components of its boundary. -/
theorem smooth_wall_global_defining_function {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    (hb : Bornology.IsBounded G) : Nonempty (RegularWallFunction G) := by
  classical
  obtain ⟨g,hg,hgn,hgs,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho isClosed_empty (empty_subset G)
  let D := (closure G)ᶜ
  obtain ⟨d,hd,hdn,hds,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := D) isClosed_closure.isOpen_compl
    isClosed_empty (empty_subset D)
  have gpos (x) (hx : x ∈ G) : 0 < g x := lt_of_le_of_ne (hgn (mem_range_self x)).1
    (ne_comm.mp (show x ∈ Function.support g from hgs.symm ▸ hx))
  have dpos (x) (hx : x ∈ D) : 0 < d x := lt_of_le_of_ne (hdn (mem_range_self x)).1
    (ne_comm.mp (show x ∈ Function.support d from hds.symm ▸ hx))
  have gzero (x) (hx : x ∉ G) : g x = 0 := Function.notMem_support.mp (hgs.symm ▸ hx)
  have dzero (x) (hx : x ∉ D) : d x = 0 := Function.notMem_support.mp (hds.symm ▸ hx)
  let b := fun x => d x-g x
  have hbsm : ContDiff ℝ ∞ b := hd.sub hg
  have bin (x) (hx : x ∈ G) : b x < 0 := by
    dsimp only [b]; rw [dzero x (not_not.mpr (subset_closure hx)),zero_sub]; exact neg_neg_of_pos (gpos x hx)
  have bout (x) (hx : x ∉ G) : 0 ≤ b x := by simpa only [b,gzero x hx,sub_zero] using (hdn (mem_range_self x)).1
  have bvac (x) (hx : x ∈ D) : 0 < b x := by
    simpa only [b,gzero x (fun hz => hx (subset_closure hz)),sub_zero] using dpos x hx
  have bwall (x) (hx : x ∈ frontier G) : b x = 0 := by
    have h := ho.frontier_eq ▸ hx
    simp [b,gzero x h.2,dzero x (not_not.mpr h.1)]
  choose O F hO hxO hF hFin hFout hFw hFder using smooth_wall_defining_patch ho hw
  have hcov : frontier G ⊆ ⋃ i, O i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxO _⟩
  obtain ⟨s,hs⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).elim_finite_subcover O hO hcov
  let ρ := fun x => b x+∑ i ∈ s, F i x
  have hρ : ContDiff ℝ ∞ ρ := hbsm.add (ContDiff.sum (fun i _ => hF i))
  have hin (x) (hx : x ∈ G) : ρ x < 0 := add_neg_of_neg_of_nonpos (bin x hx) (Finset.sum_nonpos (fun i _ => hFin i x hx))
  have hout (x) (hx : x ∈ D) : 0 < ρ x := add_pos_of_pos_of_nonneg (bvac x hx)
    (Finset.sum_nonneg (fun i _ => hFout i x (fun hz => hx (subset_closure hz))))
  have hwall (x) (hx : x ∈ frontier G) : ρ x = 0 := by simp [ρ,bwall x hx,fun i => hFw i x hx]
  have di {f : E n → ℝ} (h : ContDiff ℝ ∞ f) (ho' : ∀ y ∈ Gᶜ, 0 ≤ f y) (y : ↥(frontier G)) (hz : f y = 0) :
      0 ≤ fderiv ℝ f y (smoothWallNormal hw y) := vacuum_trace_at_zero_minimum (smooth_wall_normal_ray hw y).2
    (fun x hx => ho' x (smooth_boundary_vacuum_closure ho hw ▸ hx)) hz
    (vacuum_normal_trace_of_differential ((h.differentiable (by simp) _).hasFDerivAt))
  refine ⟨⟨ρ,hρ,fun x => ⟨hin x,fun hn => ?_⟩,fun x => ⟨hwall x,fun hz => ?_⟩,?_⟩⟩
  · by_contra hnG
    by_cases hcl : x ∈ closure G
    · exact hn.ne (hwall x (ho.frontier_eq.symm ▸ ⟨hcl,hnG⟩))
    · exact hn.not_ge (hout x hcl).le
  · rw [ho.frontier_eq]
    exact ⟨not_not.mp (fun h => (hout x h).ne' hz),fun h => (hin x h).ne hz⟩
  · intro y hy
    let z : ↥(frontier G) := ⟨y,hy⟩
    let ν := smoothWallNormal hw z
    obtain ⟨i,his,hiO⟩ := mem_iUnion₂.mp (hs hy)
    have hsum : 0 < ∑ i ∈ s, fderiv ℝ (F i) y ν := Finset.sum_pos'
      (fun i _ => di (hF i) (hFout i) z (hFw i y hy)) ⟨i,his,hFder i z hiO⟩
    have hpos := add_pos_of_nonneg_of_pos (di hbsm bout z (bwall y hy)) hsum
    have he := hbsm.differentiable (by simp) y |>.hasFDerivAt.fun_add
      (HasFDerivAt.fun_sum (u := s) (fun i _ => ((hF i).differentiable (by simp) y).hasFDerivAt))
    intro hzero
    change fderiv ℝ (fun x => b x+∑ i ∈ s, F i x) y = 0 at hzero
    rw [he.fderiv] at hzero
    have haz := congrArg (fun A : E n →L[ℝ] ℝ => A ν) hzero
    simp only [add_apply,sum_apply,zero_apply] at haz
    exact hpos.ne' haz

/-- The normalized global differential agrees everywhere on the wall with
the unit normal selected from local defining charts. -/
theorem RegularWallFunction.normal_eq {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (hw : SmoothBoundary G) (x : ↥(frontier G)) : definingUnitNormal ρ.value x = smoothWallNormal hw x :=
  (smooth_wall_normal_eq hw x isOpen_univ (mem_univ _) (ρ.smooth.differentiable (by simp) _)
    ((ρ.wall x).mp x.property) (ρ.regular x x.property) (fun y _ => ρ.inside y)).symm

end Cowling
