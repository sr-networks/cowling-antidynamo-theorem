module

public import Cowling.ClassicalParabolicWallBarrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem cartesian_gradient_linear_difference {n : ℕ} {f g : E n → ℝ} {x : E n} (a b : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => a*f y-b*g y) x = a • gradient f x-b • gradient g x := by
  ext i
  change (fderiv ℝ (fun y => a*f y-b*g y) x) _ = a*spatialPartial i f x-b*spatialPartial i g x
  rw [fderiv_fun_sub (hf.const_mul a) (hg.const_mul b),fderiv_const_mul hf a,fderiv_const_mul hg b]
  rfl

/-- A bounded source with zero initial and wall values produces at most
linear growth from the wall. The bound is uniform over time intervals.
The contribution of the source to the slope is proportional to the chosen
collar width, which can be made arbitrarily small. -/
theorem RegularWallFunction.parabolic_wall_estimate {G : Set (E 5)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {α A B : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ δ ∈ Ioc (0:ℝ) δ₀,
      ∀ {a b P F : ℝ} {u : ℝ → E 5 → ℝ} {η : ℝ → E 5 → ℝ} {v : ℝ → E 5 → E 5},
      0 ≤ P → 0 ≤ F → ContinuousOn (fun q : ℝ × E 5 => u q.1 q.2) (Icc a b ×ˢ closure G) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun t => u t x) s ∧ ContDiffAt ℝ 2 (u s) x) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, η s x ∈ Icc α A ∧ ‖v s x‖ ≤ B ∧
        |deriv (fun t => u t x) s-η s x*laplacian (u s) x-inner ℝ (v s x) (gradient (u s) x)| ≤ F) →
      (∀ s ∈ Icc a b, ∀ x ∈ closure G, |u s x| ≤ P) →
      (∀ x ∈ closure G, u a x = 0) → (∀ s ∈ Icc a b, ∀ x ∈ frontier G, u s x = 0) →
      ∀ s ∈ Icc a b, ∀ x ∈ closure G, |u s x| ≤ 2*(P/δ+δ*F/c)*|ρ.value x| := by
  obtain ⟨δ₀,c,hδ₀,hc,Hbound⟩ := ρ.parabolic_barrier ho hb hα hA hB
  refine ⟨δ₀,c,hδ₀,hc,?_⟩
  intro δ hδ a b P F u η v hP hF cont reg pde size initial wall
  have hd := hδ.1
  let L := P/δ+δ*F/c
  have hL : 0 ≤ L := add_nonneg (div_nonneg hP hd.le) (div_nonneg (mul_nonneg hd.le hF) hc.le)
  have hPδ : P ≤ L*δ := by
    have h := mul_le_mul_of_nonneg_right (show P/δ ≤ L from le_add_of_nonneg_right (div_nonneg (mul_nonneg hd.le hF) hc.le)) hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at h
  have hFδ : F ≤ L*(c/δ) := by
    have h := mul_le_mul_of_nonneg_right (show δ*F/c ≤ L from le_add_of_nonneg_left (div_nonneg hP hd.le)) (div_nonneg hc.le hd.le)
    exact (show F = δ*F/c*(c/δ) by field_simp).le.trans h
  let H := innerCollarPolynomial δ ∘ ρ.value
  have hH : ContDiff ℝ 2 H := by
    change ContDiff ℝ 2 (fun y => -2*ρ.value y-(ρ.value y)^2/δ)
    have hρ : ContDiff ℝ 2 ρ.value := ρ.smooth.of_le (by simp)
    exact (contDiff_const.mul hρ).sub ((hρ.pow 2).div_const δ)
  let K := closure G ∩ {x | -δ ≤ ρ.value x}
  let O := G ∩ {x | -δ < ρ.value x}
  have compactK : IsCompact K := hb.isCompact_closure.inter_right (isClosed_le continuous_const ρ.smooth.continuous)
  have openO : IsOpen O := ho.inter (isOpen_lt continuous_const ρ.smooth.continuous)
  have sub : O ⊆ K := fun y hy => ⟨subset_closure hy.1,le_of_lt (show -δ < ρ.value y from hy.2)⟩
  have shape (x) (hx : x ∈ K) := inner_collar_polynomial_bounds hd (show ρ.value x ∈ Icc (-δ) 0 from ⟨hx.2,(ρ.closed_inside ho x).mp hx.1⟩)
  have compare (e : ℝ) (he : |e| ≤ 1) (s) (hs : s ∈ Icc a b) (x) (hx : x ∈ K) : e*u s x ≤ L*H x := by
    let z (t : ℝ) (y : E 5) := e*u t y-L*H y
    have zcont : ContinuousOn (fun q : ℝ × E 5 => z q.1 q.2) (Icc a b ×ˢ K) :=
      (continuousOn_const.mul (cont.mono (prod_mono_right (show K ⊆ closure G from inter_subset_left)))).sub
        (continuousOn_const.mul (hH.continuous.comp continuous_snd).continuousOn)
    have est := parabolic_cylinder_maximum (u := z) (η := η) (v := v) compactK openO sub zcont (fun t ht y hy =>
      ⟨((reg t ht y hy.1).1.const_mul e).sub_const _, (contDiffAt_const.mul (reg t ht y hy.1).2).sub (contDiffAt_const.mul hH.contDiffAt)⟩) (fun t ht y hy => by
        obtain ⟨hη,hv,hres⟩ := pde t ht y hy.1
        have hreg := reg t ht y hy.1
        have hlow := Hbound δ hδ y (subset_closure hy.1) (le_of_lt (show -δ < ρ.value y from hy.2)) _ hη _ hv
        change η t y*laplacian H y+inner ℝ (v t y) (gradient H y) ≤ -c/δ at hlow
        let D := deriv (fun t => u t y) t-η t y*laplacian (u t) y-inner ℝ (v t y) (gradient (u t) y)
        have src : e*D ≤ F := (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul he hres (abs_nonneg D) zero_le_one).trans_eq (one_mul F))
        have time := ((hreg.1.hasDerivAt.const_mul e).sub_const (L*H y)).deriv
        change deriv (fun t => z t y) t = e*deriv (fun t => u t y) t at time
        refine ⟨hα.le.trans hη.1,?_⟩
        rw [time,show laplacian (z t) y = _ from cartesian_laplacian_sub (contDiffAt_const.mul hreg.2) (contDiffAt_const.mul hH.contDiffAt),
          cartesian_laplacian_const_mul hreg.2 e,cartesian_laplacian_const_mul hH.contDiffAt L,
          show gradient (z t) y = _ from cartesian_gradient_linear_difference e L (hreg.2.differentiableAt (by decide)) (hH.differentiable (by decide) y),
          inner_sub_right,real_inner_smul_right,real_inner_smul_right]
        have drift := mul_le_mul_of_nonneg_left hlow hL
        dsimp only [D] at src
        simp only [div_eq_mul_inv] at drift hFδ
        ring_nf at drift hFδ src ⊢
        linarith only [drift,hFδ,src]) (fun y hy => by
          change e*u a y-L*H y ≤ 0
          rw [initial y hy.1,mul_zero,zero_sub]
          exact neg_nonpos.mpr (mul_nonneg hL (shape y hy).1)) (fun t ht y hy => by
            change e*u t y-L*H y ≤ 0
            by_cases inside : y ∈ G
            · have edge : ρ.value y = -δ := le_antisymm (le_of_not_gt (fun h => hy.2 ⟨inside,h⟩)) hy.1.2
              have boundary : H y = δ := by change -2*ρ.value y-(ρ.value y)^2/δ = δ; rw [edge]; field_simp; ring
              have eb : e*u t y ≤ P := (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul he (size t ht y hy.1.1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
              rw [boundary]; linarith only [eb,hPδ]
            · rw [wall t ht y (ho.frontier_eq.symm ▸ ⟨hy.1.1,inside⟩),mul_zero,zero_sub]
              exact neg_nonpos.mpr (mul_nonneg hL (shape y hy.1).1))
    exact sub_nonpos.mp (est s hs x hx)
  intro s hs x hx
  have nonpos := (ρ.closed_inside ho x).mp hx
  by_cases hmem : -δ ≤ ρ.value x
  · have hK : x ∈ K := ⟨hx,hmem⟩
    have up := compare 1 (by norm_num) s hs x hK
    have dn := compare (-1) (by norm_num) s hs x hK
    have hu : |u s x| ≤ L*H x := abs_le.mpr ⟨by linarith only [dn],by linarith only [up]⟩
    exact hu.trans ((mul_le_mul_of_nonneg_left (shape x hK).2.1 hL).trans_eq (by ring))
  · have hdeep : δ ≤ |ρ.value x| := by rw [abs_of_nonpos nonpos]; linarith only [lt_of_not_ge hmem]
    exact (size s hs x hx).trans (hPδ.trans ((mul_le_mul_of_nonneg_left hdeep hL).trans
      (mul_le_mul_of_nonneg_right (by linarith : L ≤ 2*L) (abs_nonneg _))))

end Cowling
