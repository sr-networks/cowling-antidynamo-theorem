module

public import Cowling.ClassicalParabolicReflection

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling

/-- A positive two-point maximum at spatial separation at most the
comparison radius cannot occur at the initial time, on either wall, or at
the limiting separation. In the interior the reflected diffusion estimate
rules out the remaining possibility, including a maximum at the final time. -/
theorem parabolic_two_point_comparison {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {a b α B L δ M P : ℝ} {u : ℝ → E 5 → ℝ} {η : ℝ → E 5 → ℝ} {v : ℝ → E 5 → E 5}
    (hα : 0 < α) (hB : 0 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ) (h₁ : δ ≤ 1) (hM : 0 ≤ M)
    (small : δ*(16*L^2+8*B) ≤ α) (scale : 2*P ≤ M*α) (edge : 2*P ≤ M*δ^2) (slope : P ≤ M*δ)
    (cont : ContinuousOn (fun q : ℝ × E 5 => u q.1 q.2) (Icc a b ×ˢ closure G))
    (reg : ∀ t ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun s => u s x) t ∧ ContDiffAt ℝ 2 (u t) x)
    (pde : ∀ t ∈ Ioc a b, ∀ x ∈ G, α ≤ η t x ∧ ‖v t x‖ ≤ B ∧
      |deriv (fun s => u s x) t-η t x*laplacian (u t) x-inner ℝ (v t x) (gradient (u t) x)| ≤ P)
    (lip : ∀ t ∈ Ioc a b, ∀ x ∈ G, ∀ y ∈ G, |Real.sqrt (η t x)-Real.sqrt (η t y)| ≤ L*‖x-y‖)
    (size : ∀ t ∈ Icc a b, ∀ x ∈ closure G, |u t x| ≤ P) (ini : ∀ x ∈ closure G, u a x = 0)
    (wall : ∀ t ∈ Icc a b, ∀ x ∈ closure G, ∀ y ∈ frontier G, |u t x-u t y| ≤ P*‖x-y‖) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure G, ∀ y ∈ closure G, ‖x-y‖ ≤ δ →
      u t x-u t y ≤ M*parabolicModulus δ ‖x-y‖ := by
  intro t ht x hx y hy hxy
  by_contra! pos
  let K := (closure G ×ˢ closure G) ∩ {z : E 5 × E 5 | ‖z.1-z.2‖ ≤ δ}
  let D := Icc a b ×ˢ K
  let F (p : ℝ × (E 5 × E 5)) := u p.1 p.2.1-u p.1 p.2.2-M*parabolicModulus δ ‖p.2.1-p.2.2‖
  have nd : Continuous (fun z : E 5 × E 5 => ‖z.1-z.2‖) := (continuous_fst.sub continuous_snd).norm
  have kc : IsCompact K := (hb.isCompact_closure.prod hb.isCompact_closure).inter_right (isClosed_le nd continuous_const)
  have cx : ContinuousOn (fun p : ℝ × (E 5 × E 5) => u p.1 p.2.1) D :=
    cont.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ h => ⟨h.1,h.2.1.1⟩)
  have cy : ContinuousOn (fun p : ℝ × (E 5 × E 5) => u p.1 p.2.2) D :=
    cont.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn (fun _ h => ⟨h.1,h.2.1.2⟩)
  have cφ : Continuous (parabolicModulus δ) := (continuous_const.mul continuous_id).sub (continuous_id.pow 2)
  have cf : ContinuousOn F D := (cx.sub cy).sub (continuous_const.mul (cφ.comp (nd.comp continuous_snd))).continuousOn
  have here : (t,x,y) ∈ D := ⟨ht,⟨hx,hy⟩,hxy⟩
  obtain ⟨⟨s,X,Y⟩,⟨hs,⟨hX,hY⟩,hR⟩,hm⟩ := (isCompact_Icc.prod kc).exists_isMaxOn ⟨(t,x,y),here⟩ cf
  have positive : 0 < F (s,X,Y) := (sub_pos.mpr pos).trans_le (hm here)
  let r := ‖X-Y‖
  have r₀ : 0 ≤ r := norm_nonneg _
  have lower : δ*r ≤ parabolicModulus δ r := by
    change r ≤ δ at hR
    unfold parabolicModulus
    nlinarith only [mul_nonneg r₀ (sub_nonneg.mpr hR),mul_nonneg hδ.le r₀]
  have cmp : M*parabolicModulus δ r < u s X-u s Y := sub_pos.mp positive
  have nonneg := (mul_nonneg hM ((mul_nonneg hδ.le r₀).trans lower))
  have size₂ := sub_le_sub (abs_le.mp (size s hs X hX)).2 (abs_le.mp (size s hs Y hY)).1
  have mpos : 0 < M := by
    have hP : 0 < P := by linarith only [nonneg,cmp,size₂]
    by_contra! h; linarith only [hP,scale,mul_nonpos_of_nonpos_of_nonneg h hα.le]
  have time : a < s := lt_of_le_of_ne hs.1 (fun h => by
    rw [←h,ini X hX,ini Y hY,sub_self] at cmp; exact cmp.not_ge nonneg)
  have rpos : 0 < r := lt_of_le_of_ne r₀ (fun h => by
    have eq : X = Y := sub_eq_zero.mp (norm_eq_zero.mp h.symm)
    rw [eq,sub_self] at cmp; exact cmp.not_ge nonneg)
  have rlt : r < δ := lt_of_le_of_ne hR (fun h => by
    have H := mul_le_mul_of_nonneg_left lower hM
    rw [h] at H cmp
    linarith only [H,cmp,size₂,edge])
  have W := (mul_le_mul_of_nonneg_right slope r₀).trans_eq (mul_assoc ..)
  have bound : P*r < u s X-u s Y := (W.trans (mul_le_mul_of_nonneg_left lower hM)).trans_lt cmp
  have XG : X ∈ G := by
    by_contra hout
    have w := wall s hs Y hY X (ho.frontier_eq.symm ▸ ⟨hX,hout⟩)
    rw [norm_sub_rev Y X,abs_sub_comm (u s Y) (u s X)] at w
    exact bound.not_ge ((le_abs_self _).trans w)
  have YG : Y ∈ G := by
    by_contra hout
    exact bound.not_ge ((le_abs_self _).trans (wall s hs X hX Y (ho.frontier_eq.symm ▸ ⟨hY,hout⟩)))
  have si : s ∈ Ioc a b := ⟨time,hs.2⟩
  have rx := reg s si X XG
  have ry := reg s si Y YG
  have test := time_derivative_at_right_maximum time ((rx.1.hasDerivAt.sub ry.1.hasDerivAt).sub_const (M*parabolicModulus δ r))
    (fun k h => hm (show (k,X,Y) ∈ D from ⟨⟨h.1,h.2.trans hs.2⟩,⟨hX,hY⟩,hR⟩))
  have spatial : IsLocalMax (fun z : E 5 × E 5 => u s z.1-u s z.2-M*parabolicModulus δ ‖z.1-z.2‖) (X,Y) := by
    have op : IsOpen ((G ×ˢ G) ∩ {z : E 5 × E 5 | ‖z.1-z.2‖ < δ}) := (ho.prod ho).inter (isOpen_lt nd continuous_const)
    filter_upwards [op.mem_nhds (show (X,Y) ∈ (G ×ˢ G) ∩ {z : E 5 × E 5 | ‖z.1-z.2‖ < δ} from ⟨⟨XG,YG⟩,rlt⟩)] with z hz
    exact hm (show (s,z) ∈ D from ⟨hs,⟨subset_closure hz.1.1,subset_closure hz.1.2⟩,(show ‖z.1-z.2‖ < δ from hz.2).le⟩)
  have px := pde s si X XG
  have py := pde s si Y YG
  exact parabolic_contact_contradiction rx.2 ry.2 mpos scale hα hB hL px.1 py.1 rpos rlt h₁ small
    (lip s si X XG Y YG) px.2.1 py.2.1 px.2.2 py.2.2 test spatial

/-- On a bounded open set, an increment bound from every wall point,
bounded forcing, and zero initial data control all spatial gradients.
The time dependence of diffusivity and drift requires no derivative bound. -/
theorem parabolic_gradient_from_boundary_increments {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {α B L : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b P : ℝ} {u : ℝ → E 5 → ℝ} {η : ℝ → E 5 → ℝ} {v : ℝ → E 5 → E 5},
      0 ≤ P → ContinuousOn (fun q : ℝ × E 5 => u q.1 q.2) (Icc a b ×ˢ closure G) →
      (∀ t ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun s => u s x) t ∧ ContDiffAt ℝ 2 (u t) x) →
      (∀ t ∈ Ioc a b, ∀ x ∈ G, α ≤ η t x ∧ ‖v t x‖ ≤ B ∧
        |deriv (fun s => u s x) t-η t x*laplacian (u t) x-inner ℝ (v t x) (gradient (u t) x)| ≤ P) →
      (∀ t ∈ Ioc a b, ∀ x ∈ G, ∀ y ∈ G, |Real.sqrt (η t x)-Real.sqrt (η t y)| ≤ L*‖x-y‖) →
      (∀ t ∈ Icc a b, ∀ x ∈ closure G, |u t x| ≤ P) → (∀ x ∈ closure G, u a x = 0) →
      (∀ t ∈ Icc a b, ∀ x ∈ closure G, ∀ y ∈ frontier G, |u t x-u t y| ≤ P*‖x-y‖) →
      ∀ t ∈ Ioc a b, ∀ x ∈ G, ‖gradient (u t) x‖ ≤ K*P := by
  let H := 1+16*L^2+8*B
  have hH : 0 < H := by dsimp only [H]; positivity
  let δ := min 1 (α/H)
  have hd : 0 < δ := lt_min zero_lt_one (div_pos hα hH)
  have small : δ*(16*L^2+8*B) ≤ α := (mul_le_mul_of_nonneg_left (by dsimp only [H]; linarith : 16*L^2+8*B ≤ H) hd.le).trans
    ((le_div_iff₀ hH).mp (min_le_right ..))
  let N := max (2/δ^2) (max (1/δ) (2/α))
  have n₁ : 2/δ^2 ≤ N := le_max_left ..
  have n₂ : 1/δ ≤ N := (le_max_left ..).trans (le_max_right ..)
  have n₃ : 2/α ≤ N := (le_max_right ..).trans (le_max_right ..)
  have hN := (div_pos (by norm_num : (0:ℝ) < 2) (sq_pos_of_pos hd)).trans_le n₁
  refine ⟨N*(4*δ),by positivity,?_⟩
  intro a b P u η v hP cont reg pde lip size ini wall t ht x hx
  let M := N*P
  have hM : 0 ≤ M := mul_nonneg hN.le hP
  have scale : 2*P ≤ M*α := by dsimp only [M]; nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp n₃) hP]
  have edge : 2*P ≤ M*δ^2 := by dsimp only [M]; nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hd)).mp n₁) hP]
  have slope : P ≤ M*δ := by dsimp only [M]; nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp n₂) hP]
  have cmp := parabolic_two_point_comparison ho hb hα hB hL hd (min_le_left ..) hM small scale edge slope cont reg pde lip size ini wall
  apply gradient_of_upper_increments (by positivity) ((reg t ht x hx).2.differentiableAt (by decide))
  have near : ∀ᶠ z in 𝓝 x, ‖z-x‖ < δ := (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (by simpa using hd)
  filter_upwards [ho.mem_nhds hx,near] with z hz hd'
  have R := cmp t (Ioc_subset_Icc_self ht) z (subset_closure hz) x (subset_closure hx) hd'.le
  have up : parabolicModulus δ ‖z-x‖ ≤ 4*δ*‖z-x‖ := sub_le_self _ (sq_nonneg _)
  exact R.trans ((mul_le_mul_of_nonneg_left up hM).trans_eq (by dsimp only [M]; ring))

end Cowling
