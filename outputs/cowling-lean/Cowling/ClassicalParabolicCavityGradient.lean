module

public import Cowling.ClassicalParabolicLift
public import Cowling.ClassicalParabolicIncrement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Fixed boundary profiles allow an arbitrarily small coefficient on their
amplitude derivatives in the wall estimate. A spatial Lipschitz bound for
the square root of diffusivity also gives a gradient estimate throughout
the conductor from the same data. -/
theorem parabolic_wall_and_bulk_gradient_with_modes {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (smooth : SmoothBoundary G) {n : ℕ} {ψ : Fin n → E 5 → ℝ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j))
    {α A B L ε : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ {a b P X : ℝ} {r : ℝ → E 5 → ℝ} {d : ℝ → Fin n → ℝ}
      {η : ℝ → E 5 → ℝ} {v : ℝ → E 5 → E 5}, 0 ≤ P → 0 ≤ X →
      ContinuousOn (fun q : ℝ × E 5 => r q.1 q.2) (Icc a b ×ˢ closure G) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun t => r t x) s ∧ ContDiffAt ℝ 2 (r s) x) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, η s x ∈ Icc α A ∧ ‖v s x‖ ≤ B ∧
        |deriv (fun t => r t x) s-η s x*laplacian (r s) x-inner ℝ (v s x) (gradient (r s) x)| ≤ P) →
      (∀ s ∈ Icc a b, ∀ x ∈ closure G, |r s x| ≤ P) →
      (∀ x ∈ closure G, r a x = 0) → (∀ s ∈ Icc a b, ∀ y ∈ frontier G, r s y = wallModeSum ψ (d s) y) →
      (∀ j, d a j = 0 ∧ ContinuousOn (fun t => d t j) (Icc a b) ∧
        ∀ s ∈ Ioc a b, DifferentiableAt ℝ (fun t => d t j) s) →
      (∀ s ∈ Icc a b, ∀ j, |d s j| ≤ P) →
      (∀ s ∈ Ioc a b, ∀ j, |deriv (fun t => d t j) s| ≤ X) →
      (∀ s ∈ Icc a b, ∀ y ∈ frontier G, ContDiffAt ℝ 1 (r s) y → ‖gradient (r s) y‖ ≤ K*P+ε*X) ∧
      ((∀ s ∈ Ioc a b, ∀ x ∈ G, ∀ y ∈ G, |Real.sqrt (η s x)-Real.sqrt (η s y)| ≤ L*‖x-y‖) →
        ∀ s ∈ Ioc a b, ∀ x ∈ G, ‖gradient (r s) x‖ ≤ J*(P+X)) := by
  obtain ⟨H,hH,bounds⟩ := compact_wall_mode_bounds hψ hb.isCompact_closure
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  let e := ε/H
  have he : 0 < e := div_pos hε hH₀
  obtain ⟨K,hK,small⟩ := parabolic_small_wall_gradient ho hb smooth hα hA hB he
  let C := 1+(A+B)*H
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (add_nonneg hA hB) hH₀.le)
  obtain ⟨T,hT,inside⟩ := parabolic_gradient_from_boundary_increments ho hb hα hB hL
  let Q := max (1+H) (max (C+H) (K*(1+H)+e*(C+H)))
  have hQ : 0 < Q := (by positivity : 0 < 1+H).trans_le (le_max_left ..)
  refine ⟨K*(1+H)+e*C+H,T*Q+H,by positivity,by positivity,?_⟩
  intro a b P X r d η v hP hX cont reg pde size ini wall node val rate
  let S := fun t => wallModeSum ψ (d t)
  let Z := fun t x => r t x-S t x
  let F := C*P+H*X
  have fpos : 0 ≤ F := add_nonneg (mul_nonneg hC.le hP) (mul_nonneg hH₀.le hX)
  have sc : ContinuousOn (fun q : ℝ × E 5 => S q.1 q.2) (Icc a b ×ˢ closure G) :=
    continuousOn_finsetSum _ (fun j _ => (((node j).2.1.comp continuous_fst.continuousOn (fun _ h => h.1))).mul
      (((hψ j).continuous.comp continuous_snd).continuousOn))
  have zc : ContinuousOn (fun q : ℝ × E 5 => Z q.1 q.2) (Icc a b ×ˢ closure G) := cont.sub sc
  have sb (t x) : ContDiffAt ℝ 2 (S t) x := (wall_mode_sum_spatial hψ (d t) x).1.contDiffAt.of_le (by simp)
  have sj (t) (ht : t ∈ Ioc a b) (x) := wall_mode_sum_time ψ (fun j => (node j).2.2 t ht) x
  have zreg (t) (ht : t ∈ Ioc a b) (x) (hx : x ∈ G) : DifferentiableAt ℝ (fun s => Z s x) t ∧ ContDiffAt ℝ 2 (Z t) x :=
    ⟨((reg t ht x hx).1.sub (sj t ht x).differentiableAt),(reg t ht x hx).2.sub (sb t x)⟩
  have grad {t x} (h : DifferentiableAt ℝ (r t) x) : gradient (Z t) x = gradient (r t) x-gradient (S t) x := by
    simpa only [one_mul,one_smul] using cartesian_gradient_linear_difference 1 1 h ((sb t x).differentiableAt (by decide))
  have bulk (t) (ht : t ∈ Ioc a b) (x) (hx : x ∈ G) : η t x ∈ Icc α A ∧ ‖v t x‖ ≤ B ∧
      |deriv (fun s => Z s x) t-η t x*laplacian (Z t) x-inner ℝ (v t x) (gradient (Z t) x)| ≤ F := by
    obtain ⟨hη,hv,hres⟩ := pde t ht x hx
    refine ⟨hη,hv,?_⟩
    have hη₀ := hα.le.trans hη.1
    have sr := bounds hP (d t) (val t (Ioc_subset_Icc_self ht)) x (subset_closure hx)
    have sd := (bounds hX _ (rate t ht) x (subset_closure hx)).1
    let Δt := wallModeSum ψ (fun j => deriv (fun s => d s j) t) x
    change |Δt| ≤ H*X at sd
    have rt := reg t ht x hx
    have dt := (rt.1.hasDerivAt.sub (sj t ht x)).deriv
    change deriv (fun t => Z t x) t = deriv (fun t => r t x) t-Δt at dt
    rw [dt,show laplacian (Z t) x = _ from cartesian_laplacian_sub rt.2 (sb t x),grad (rt.2.differentiableAt (by decide)),inner_sub_right]
    let res := deriv (fun s => r s x) t-η t x*laplacian (r t) x-inner ℝ (v t x) (gradient (r t) x)
    have b₁ : |η t x*laplacian (S t) x| ≤ A*(H*P) := by rw [abs_mul,abs_of_nonneg hη₀]; exact mul_le_mul hη.2 sr.2.2 (abs_nonneg _) hA
    have b₂ := (abs_real_inner_le_norm (v t x) (gradient (S t) x)).trans (mul_le_mul hv sr.2.1 (norm_nonneg _) hB)
    calc _ = |(res-Δt)+(η t x*laplacian (S t) x+inner ℝ (v t x) (gradient (S t) x))| := congrArg abs (by dsimp only [res]; ring)
         _ ≤ (P+H*X)+(A*(H*P)+B*(H*P)) := (abs_add_le ..).trans (add_le_add
           ((abs_sub ..).trans (add_le_add hres sd)) ((abs_add_le ..).trans (add_le_add b₁ b₂)))
         _ = F := by dsimp only [F,C]; ring
  have zsize (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ closure G) : |Z t x| ≤ (1+H)*P :=
    (abs_sub ..).trans ((add_le_add (size t ht x hx) (bounds hP _ (val t ht) x hx).1).trans_eq (by ring))
  have zini (x) (hx : x ∈ closure G) : Z a x = 0 := by simp [Z,S,ini x hx,wallModeSum,fun j => (node j).1]
  have zwall (t) (ht : t ∈ Icc a b) (y) (hy : y ∈ frontier G) : Z t y = 0 := sub_eq_zero.mpr (wall t ht y hy)
  constructor
  · intro t ht y hy ry
    have zg := (small (mul_nonneg (by linarith : 0 ≤ 1+H) hP) fpos zc zreg bulk zsize zini zwall t ht y hy).1
      (ry.sub ((sb t y).of_le (by decide)))
    have eq : gradient (r t) y = gradient (Z t) y+gradient (S t) y := by rw [grad ry.differentiableAt_one,sub_add_cancel]
    rw [eq]
    have sg := (bounds hP _ (val t ht) y (frontier_subset_closure hy)).2.1
    refine (norm_add_le ..).trans ((add_le_add zg sg).trans_eq ?_)
    have ee : e*H = ε := div_mul_cancel₀ _ hH₀.ne'
    dsimp only [F]; linear_combination X*ee

  · intro lip t ht x hx
    let W := P+X
    have hW : 0 ≤ W := add_nonneg hP hX
    have pW : P ≤ W := le_add_of_nonneg_right hX
    have xW : X ≤ W := le_add_of_nonneg_left hP
    have sbnd : (1+H)*P ≤ (1+H)*W := mul_le_mul_of_nonneg_left pW (by positivity)
    have fbnd : F ≤ (C+H)*W := by
      exact (add_le_add (mul_le_mul_of_nonneg_left pW hC.le) (mul_le_mul_of_nonneg_left xW hH₀.le)).trans_eq (add_mul C H W).symm
    have sP : (1+H)*P ≤ Q*W := sbnd.trans (mul_le_mul_of_nonneg_right (le_max_left (1+H) _) hW)
    have sF : F ≤ Q*W := fbnd.trans (mul_le_mul_of_nonneg_right ((le_max_left (C+H) _).trans (le_max_right (1+H) _)) hW)
    have layer := small (mul_nonneg (by positivity : 0 ≤ 1+H) hP) fpos zc zreg bulk zsize zini zwall
    have Gbound := inside (η := η) (v := v) (mul_nonneg hQ.le hW) zc zreg (fun s hs y hy => by
      obtain ⟨ell,drift,res⟩ := bulk s hs y hy
      exact ⟨ell.1,drift,res.trans sF⟩) lip (fun s hs z hz => (zsize s hs z hz).trans sP) zini
      (fun s hs z hz y hy => by
        rw [zwall s hs y hy,sub_zero]
        have sc : K*((1+H)*P)+e*F ≤ (K*(1+H)+e*(C+H))*W :=
          (add_le_add (mul_le_mul_of_nonneg_left sbnd hK.le) (mul_le_mul_of_nonneg_left fbnd he.le)).trans_eq (by ring)
        have sc' : K*((1+H)*P)+e*F ≤ Q*W := sc.trans (mul_le_mul_of_nonneg_right
          ((le_max_right (C+H) _).trans (le_max_right (1+H) _)) hW)
        exact ((layer s hs y hy).2 z hz).trans (mul_le_mul_of_nonneg_right sc' (norm_nonneg _))) t ht x hx
    have eq : gradient (r t) x = gradient (Z t) x+gradient (S t) x := by
      rw [grad ((reg t ht x hx).2.differentiableAt (by decide)),sub_add_cancel]
    rw [eq]
    have sg := (bounds hP _ (val t (Ioc_subset_Icc_self ht)) x (subset_closure hx)).2.1
    exact (norm_add_le ..).trans ((add_le_add Gbound (sg.trans (mul_le_mul_of_nonneg_left pW hH₀.le))).trans_eq (by dsimp only [W]; ring))

/-- For boundary values that are finite sums of fixed spatial profiles,
the coefficient multiplying the time derivatives of their amplitudes in
the wall gradient estimate can be made arbitrarily small. -/
theorem parabolic_wall_gradient_with_modes {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (smooth : SmoothBoundary G) {n : ℕ} {ψ : Fin n → E 5 → ℝ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j))
    {α A B ε : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b P X : ℝ} {r : ℝ → E 5 → ℝ} {d : ℝ → Fin n → ℝ}
      {η : ℝ → E 5 → ℝ} {v : ℝ → E 5 → E 5}, 0 ≤ P → 0 ≤ X →
      ContinuousOn (fun q : ℝ × E 5 => r q.1 q.2) (Icc a b ×ˢ closure G) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun t => r t x) s ∧ ContDiffAt ℝ 2 (r s) x) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, η s x ∈ Icc α A ∧ ‖v s x‖ ≤ B ∧
        |deriv (fun t => r t x) s-η s x*laplacian (r s) x-inner ℝ (v s x) (gradient (r s) x)| ≤ P) →
      (∀ s ∈ Icc a b, ∀ x ∈ closure G, |r s x| ≤ P) →
      (∀ x ∈ closure G, r a x = 0) → (∀ s ∈ Icc a b, ∀ y ∈ frontier G, r s y = wallModeSum ψ (d s) y) →
      (∀ j, d a j = 0 ∧ ContinuousOn (fun t => d t j) (Icc a b) ∧
        ∀ s ∈ Ioc a b, DifferentiableAt ℝ (fun t => d t j) s) →
      (∀ s ∈ Icc a b, ∀ j, |d s j| ≤ P) →
      (∀ s ∈ Ioc a b, ∀ j, |deriv (fun t => d t j) s| ≤ X) →
      ∀ s ∈ Icc a b, ∀ y ∈ frontier G, ContDiffAt ℝ 1 (r s) y → ‖gradient (r s) y‖ ≤ K*P+ε*X := by
  obtain ⟨K,J,hK,_,est⟩ := parabolic_wall_and_bulk_gradient_with_modes ho hb smooth hψ hα hA hB (L := 0) le_rfl hε
  refine ⟨K,hK,?_⟩
  intro a b P X r d η v hP hX cont reg pde size ini wall node val rate
  exact (est hP hX cont reg pde size ini wall node val rate).1

end Cowling
