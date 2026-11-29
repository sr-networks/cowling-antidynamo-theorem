module

public import Cowling.ClassicalVacuumComparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- A differentiable function at a maximum over a time interval ending at
that point has a nonnegative time derivative. -/
theorem time_derivative_at_right_maximum {f : ℝ → ℝ} {a t v : ℝ} (ht : a < t)
    (h : HasDerivAt f v t) (hm : ∀ s ∈ Icc a t, f s ≤ f t) : 0 ≤ v := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs ha
  rw [slope_def_field]
  rw [div_eq_mul_inv]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm s ⟨le_of_lt ha,le_of_lt hs⟩)) (inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hs)))

/-- At a local spatial maximum the Cartesian gradient vanishes and the
Cartesian Laplacian is nonpositive. -/
theorem cartesian_maximum_jet {n : ℕ} {f : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) : gradient f x = 0 ∧ laplacian f x ≤ 0 := by
  constructor
  · ext i
    simp [gradient,spatialPartial,hm.fderiv_eq_zero]
  · have hn := cartesian_laplacian_minimum h.neg hm.neg
    have he := cartesian_laplacian_const_mul h (-1)
    simp only [neg_one_mul] at he
    rw [he] at hn
    linarith

/-- The classical scalar parabolic maximum principle on a compact cylinder
requires an open spatial interior and prescribed values on its complement
in the compact spatial set. The scalar diffusivity and drift may vary in time. -/
theorem parabolic_cylinder_maximum {n : ℕ} {K G : Set (E n)} (hK : IsCompact K) (ho : IsOpen G)
    (hGK : G ⊆ K) {a b : ℝ} {u : ℝ → E n → ℝ} {η : ℝ → E n → ℝ} {v : ℝ → E n → E n}
    (hc : ContinuousOn (fun q : ℝ × E n => u q.1 q.2) (Icc a b ×ˢ K))
    (hreg : ∀ s ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun t => u t x) s ∧ ContDiffAt ℝ 2 (u s) x)
    (hpde : ∀ s ∈ Ioc a b, ∀ x ∈ G, 0 ≤ η s x ∧
      deriv (fun t => u t x) s ≤ η s x*laplacian (u s) x+inner ℝ (v s x) (gradient (u s) x))
    (hinit : ∀ x ∈ K, u a x ≤ 0) (hwall : ∀ s ∈ Icc a b, ∀ x ∈ K \ G, u s x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, u t x ≤ 0 := by
  intro t ht x hx
  by_contra! pos
  let ε := u t x/(2*(b-a+1))
  have hε : 0 < ε := div_pos pos (by linarith only [ht.1,ht.2])
  have he : ε*(2*(b-a+1)) = u t x := div_mul_cancel₀ _ (by linarith only [ht.1,ht.2])
  let F (q : ℝ × E n) := u q.1 q.2-ε*(q.1-a)
  have hF : ContinuousOn F (Icc a b ×ˢ K) := hc.sub (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t,x),ht,hx⟩ hF
  have hpos : 0 < F (s,y) := by
    apply lt_of_lt_of_le _ (hmax (show (t,x) ∈ Icc a b ×ˢ K from ⟨ht,hx⟩))
    dsimp only [F]
    nlinarith only [he,hε,mul_nonneg hε.le (sub_nonneg.mpr ht.2),mul_nonneg hε.le (sub_nonneg.mpr ht.1)]
  have hsy : 0 < u s y := lt_of_lt_of_le hpos (sub_le_self _ (mul_nonneg hε.le (sub_nonneg.mpr hs.1)))
  have hst : a < s := lt_of_le_of_ne hs.1 (fun eq => hsy.not_ge (eq ▸ hinit y hy))
  have hin : y ∈ G := by by_contra hn; exact hsy.not_ge (hwall s hs y ⟨hy,hn⟩)
  have reg := hreg s ⟨hst,hs.2⟩ y hin
  have tm := time_derivative_at_right_maximum hst (reg.1.hasDerivAt.sub (((hasDerivAt_id' s).sub_const a).const_mul ε))
    (fun r hr => hmax (show (r,y) ∈ Icc a b ×ˢ K from ⟨⟨hr.1,hr.2.trans hs.2⟩,hy⟩))
  have sp : IsLocalMax (u s) y := by
    filter_upwards [ho.mem_nhds hin] with z hz
    have h := hmax (show (s,z) ∈ Icc a b ×ˢ K from ⟨hs,hGK hz⟩)
    exact (sub_le_sub_iff_right (ε*(s-a))).mp h
  obtain ⟨zero,lap⟩ := cartesian_maximum_jet reg.2 sp
  obtain ⟨hη,pde⟩ := hpde s ⟨hst,hs.2⟩ y hin
  rw [zero,inner_zero_right,add_zero] at pde
  change 0 ≤ deriv (fun r => u r y) s-ε*1 at tm
  linarith only [hε,tm,pde,mul_nonpos_of_nonneg_of_nonpos hη lap]

end Cowling
