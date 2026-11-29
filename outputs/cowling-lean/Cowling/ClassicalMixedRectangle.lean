module

public import Cowling.Model
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Cowling

/-- On a square, its four-corner increment is its area times a mixed derivative
at an interior point. Only the two indicated first differentiations occur. -/
theorem rectangle_increment_mean_value {f g k : ℝ → ℝ → ℝ} {h : ℝ} (hp : 0 < h)
    (hg : ∀ s ∈ Icc 0 h, ∀ r ∈ Icc 0 h, HasDerivAt (f s) (g s r) r)
    (hk : ∀ s ∈ Icc 0 h, ∀ r ∈ Icc 0 h, HasDerivAt (fun t => g t r) (k s r) s) :
    ∃ s ∈ Ioo 0 h, ∃ r ∈ Ioo 0 h, f h h-f h 0-f 0 h+f 0 0 = h^2*k s r := by
  have left : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl,hp.le⟩
  have right : h ∈ Icc 0 h := ⟨hp.le,le_rfl⟩
  have first (r) (hr : r ∈ Icc 0 h) := (hg h right r hr).sub (hg 0 left r hr)
  obtain ⟨r,hr,A⟩ := exists_hasDerivAt_eq_slope (fun r => f h r-f 0 r) (fun r => g h r-g 0 r) hp
    (fun r hr => (first r hr).continuousAt.continuousWithinAt) (fun r hr => first r (Ioo_subset_Icc_self hr))
  obtain ⟨s,hs,B⟩ := exists_hasDerivAt_eq_slope (fun t => g t r) (fun s => k s r) hp
    (fun s hs => (hk s hs r (Ioo_subset_Icc_self hr)).continuousAt.continuousWithinAt)
    (fun s hs => hk s (Ioo_subset_Icc_self hs) r (Ioo_subset_Icc_self hr))
  refine ⟨s,hs,r,hr,?_⟩
  simp only [sub_zero] at A B
  rw [eq_div_iff hp.ne'] at A B
  linear_combination -A-h*B

/-- Continuous mixed time and space derivatives commute. The calculation uses
two orders of the rectangular mean-value theorem and takes a shrinking square.
It requires no second derivative in either unmixed direction. -/
theorem continuous_mixed_partials_commute {f x y a b : ℝ → ℝ → ℝ}
    (jets : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), HasDerivAt (fun r => f p.1 r) (y p.1 p.2) p.2 ∧
      HasDerivAt (fun s => y s p.2) (a p.1 p.2) p.1 ∧
      HasDerivAt (fun s => f s p.2) (x p.1 p.2) p.1 ∧ HasDerivAt (fun r => x p.1 r) (b p.1 p.2) p.2)
    (ca : ContinuousAt (fun p : ℝ × ℝ => a p.1 p.2) (0,0))
    (cb : ContinuousAt (fun p : ℝ × ℝ => b p.1 p.2) (0,0)) : a 0 0 = b 0 0 := by
  by_contra ne
  let ε := dist (a 0 0) (b 0 0)/3
  have pe : 0 < ε := div_pos (dist_pos.mpr ne) (by norm_num)
  obtain ⟨δ,pδ,c⟩ := Metric.eventually_nhds_iff.mp (jets.and
    ((Metric.tendsto_nhds.mp ca.tendsto ε pe).and (Metric.tendsto_nhds.mp cb.tendsto ε pe)))
  let h := δ/2
  have ph : 0 < h := half_pos pδ
  have sq (s r : ℝ) (hs : s ∈ Icc 0 h) (hr : r ∈ Icc 0 h) : dist (s,r) (0,0) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hs.1,abs_of_nonneg hr.1]
    exact max_lt (hs.2.trans_lt (half_lt_self pδ)) (hr.2.trans_lt (half_lt_self pδ))
  have point (s r : ℝ) (hs : s ∈ Icc 0 h) (hr : r ∈ Icc 0 h) := c (sq s r hs hr)
  obtain ⟨s,hs,r,hr,A⟩ := rectangle_increment_mean_value (f := f) ph
    (fun s hs r hr => (point s r hs hr).1.1) (fun s hs r hr => (point s r hs hr).1.2.1)
  obtain ⟨u,hu,v,hv,B⟩ := rectangle_increment_mean_value (f := fun r s => f s r) ph
    (fun r hr s hs => (point s r hs hr).1.2.2.1) (fun r hr s hs => (point s r hs hr).1.2.2.2)
  have equal : a s r = b v u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ph.ne')
    linarith only [A,B]
  have nearA := (point s r (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hr)).2.1
  have nearB := (point v u (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hu)).2.2
  change dist (a s r) (a 0 0) < ε at nearA
  change dist (b v u) (b 0 0) < ε at nearB
  have tri := dist_triangle (a 0 0) (a s r) (b 0 0)
  rw [dist_comm (a 0 0) (a s r)] at tri
  rw [equal] at tri nearA
  dsimp [ε] at nearA nearB
  linarith only [nearA,nearB,tri,dist_nonneg (x := a 0 0) (y := b 0 0)]

end Cowling
