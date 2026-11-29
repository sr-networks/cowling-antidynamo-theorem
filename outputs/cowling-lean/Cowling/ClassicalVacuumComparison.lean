module

public import Cowling.ClassicalLaplacianEquation
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace Cowling

/-- At a local minimum every coordinate second derivative is nonnegative.
Consequently the Cartesian Laplacian is nonnegative in every dimension. -/
theorem cartesian_laplacian_minimum {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) : 0 ≤ laplacian u x := by
  apply Finset.sum_nonneg
  intro i _
  let v := EuclideanSpace.single i (1:ℝ)
  let A (s : ℝ) := x+s • v
  have hA (s : ℝ) : HasDerivAt A v s := by
    simpa only [A,Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const s x).add ((hasDerivAt_id' s).smul_const v)
  have h₀ : A 0 = x := by simp [A]
  have h := h₀.symm ▸ hu
  have he : deriv (u ∘ A) =ᶠ[𝓝 0] spatialPartial i u ∘ A :=
    ((hA 0).continuousAt.eventually ((show ContDiffAt ℝ 2 u (A 0) from h).eventually (by decide))).mono
      (fun s hs => ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hA s)).deriv)
  have h₂ : deriv (deriv (u ∘ A)) 0 = spatialPartial i (spatialPartial i u) x := by
    rw [he.deriv_eq,←h₀]
    exact ((cartesian_partial_regular h (m := 1) (by decide) i).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 (hA 0)).deriv
  rw [←h₂]
  have hmin := (show IsLocalMin u (A 0) from h₀.symm ▸ hm).comp_continuous (hA 0).continuousAt
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn hmin.deriv_eq_zero
    ((show ContDiffAt ℝ 2 u (A 0) from h).continuousAt.comp (hA 0).continuousAt)
  have hc : u ∘ A =ᶠ[𝓝 0] fun _ => (u ∘ A) 0 := by
    filter_upwards [show ∀ᶠ s in 𝓝 0, (u ∘ A) s ≤ (u ∘ A) 0 from hmax,
      show ∀ᶠ s in 𝓝 0, (u ∘ A) 0 ≤ (u ∘ A) s from hmin] with s hs ht using le_antisymm hs ht
  exact hn.ne (by simpa using hc.deriv.deriv_eq)

theorem cartesian_laplacian_coordinate_square {n : ℕ} (i : Fin n) (x : E n) :
    laplacian (fun y : E n => (y i)^2) x = 2 := by
  let c := (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
  have h (j : Fin n) : spatialPartial j c = fun _ => if i=j then 1 else 0 := by
    funext y
    change (fderiv ℝ c y) (EuclideanSpace.single j 1) = _
    rw [c.fderiv]
    simp [c,EuclideanSpace.single]
  have hz : laplacian c x = 0 := by simp [laplacian,h,spatialPartial]
  have hg : dot (gradient c x) (gradient c x) = 1 := by simp [dot,gradient,h]
  have hp := cartesian_laplacian_product (c.contDiff.contDiffAt (x := x) : ContDiffAt ℝ 2 c x)
    (c.contDiff.contDiffAt (x := x) : ContDiffAt ℝ 2 c x)
  change laplacian (fun y => (c y)^2) x = 2
  simpa only [←sq,hz,hg,mul_zero,zero_add,mul_one] using hp

/-- A continuous superharmonic function on a bounded open set is
nonnegative on its closure whenever its wall values are nonnegative. -/
theorem bounded_vacuum_minimum {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {u : E n → ℝ} (hc : ContinuousOn u (closure D))
    (hreg : ∀ y ∈ D, ContDiffAt ℝ 2 u y) (hL : ∀ y ∈ D, laplacian u y ≤ 0)
    (hwall : ∀ y ∈ frontier D, 0 ≤ u y) : ∀ x ∈ closure D, 0 ≤ u x := by
  intro x hx
  by_contra! hxneg
  obtain ⟨R,hR,hr⟩ := hb.closure.exists_pos_norm_le
  let ε := -u x/(2*(R^2+1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hxneg) (by positivity)
  have hsmall : ε*(2*(R^2+1)) = -u x := div_mul_cancel₀ _ (by positivity)
  let b (y : E n) := (y 0)^2
  have hbs : ContDiff ℝ 2 b := (EuclideanSpace.proj 0 : E n →L[ℝ] ℝ).contDiff.pow 2
  let f (y : E n) := u y-ε*b y
  obtain ⟨y,hy,hmin⟩ := hb.isCompact_closure.exists_isMinOn ⟨x,hx⟩
    (f := f) (hc.sub (continuousOn_const.mul hbs.continuous.continuousOn))
  have hfx : f y ≤ u x := (hmin hx).trans (sub_le_self _ (mul_nonneg hε.le (sq_nonneg _)))
  have hin : y ∈ D := by
    by_contra hout
    have hw := hwall y (ho.frontier_eq.symm ▸ ⟨hy,hout⟩)
    have hyr : |y 0| ≤ R := (PiLp.norm_apply_le y 0).trans (hr y hy)
    have hsq : b y ≤ R^2 := by simpa only [b,sq_abs] using (sq_le_sq₀ (abs_nonneg (y 0)) hR.le).mpr hyr
    dsimp only [f] at hfx
    nlinarith only [mul_le_mul_of_nonneg_left hsq hε.le,hfx,hsmall,hε,hw,hxneg]
  have hloc := hmin.isLocalMin (Filter.mem_of_superset (ho.mem_nhds hin) subset_closure)
  have h := cartesian_laplacian_minimum ((hreg y hin).sub (contDiffAt_const.mul hbs.contDiffAt)) hloc
  rw [cartesian_laplacian_sub (hreg y hin) (contDiffAt_const.mul hbs.contDiffAt),
    cartesian_laplacian_const_mul hbs.contDiffAt ε,show laplacian b y = 2 from cartesian_laplacian_coordinate_square 0 y] at h
  linarith only [h,hL y hin,hε]

/-- This filter describes escape to infinity inside the closure of a vacuum
region. For an enclosed cavity its boundedness makes the filter empty. -/
def vacuumInfinity {n : ℕ} (D : Set (E n)) : Filter (E n) :=
  comap (fun y : E n => ‖y‖) atTop ⊓ 𝓟 (closure D)

theorem vacuumInfinity_bounded {n : ℕ} {D : Set (E n)} (hb : Bornology.IsBounded D) : vacuumInfinity D = ⊥ := by
  obtain ⟨R,_,hr⟩ := hb.closure.exists_pos_norm_le
  apply empty_mem_iff_bot.mp
  rw [vacuumInfinity,mem_inf_principal]
  change ∀ᶠ x in comap (fun y : E n => ‖y‖) atTop, x ∈ closure D → x ∈ (∅ : Set (E n))
  apply eventually_comap.mpr
  filter_upwards [eventually_gt_atTop R] with s hs x hxs hx
  exact False.elim ((hxs ▸ hr x hx).not_gt hs)

/-- Boundary comparison holds on an arbitrary open vacuum region, including
the unbounded exterior, if its limiting value at infinity is nonnegative. -/
theorem vacuum_minimum {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D) {u : E n → ℝ}
    (hc : ContinuousOn u (closure D)) (hreg : ∀ y ∈ D, ContDiffAt ℝ 2 u y)
    (hL : ∀ y ∈ D, laplacian u y ≤ 0) (hwall : ∀ y ∈ frontier D, 0 ≤ u y)
    {a : ℝ} (hfar : Tendsto u (vacuumInfinity D) (𝓝 a)) (ha : 0 ≤ a) : ∀ x ∈ closure D, 0 ≤ u x := by
  intro x hx
  by_contra! hn
  by_cases hin : x ∈ D
  · let e := -u x/2
    have he : 0 < e := by dsimp [e]; linarith
    have h := hfar.eventually (Ioi_mem_nhds (show -e < a by linarith))
    change ∀ᶠ y in comap (fun y : E n => ‖y‖) atTop ⊓ 𝓟 (closure D), -e < u y at h
    obtain ⟨R,hr⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp h))
    let r := max R ‖x‖+1
    have hrR : R ≤ r := by dsimp [r]; linarith only [le_max_left R ‖x‖]
    have hrx : ‖x‖ < r := by dsimp [r]; linarith only [le_max_right R ‖x‖]
    let S := D ∩ ball (0 : E n) r
    have hsubset : closure S ⊆ closure D := closure_mono inter_subset_left
    let v (y : E n) := u y-(-e)
    have hC : ContinuousOn v (closure S) := (hc.mono hsubset).sub continuousOn_const
    have hD (y) (hy : y ∈ S) : ContDiffAt ℝ 2 v y := (hreg y hy.1).sub contDiffAt_const
    have hV (y) (hy : y ∈ S) : laplacian v y ≤ 0 := by
      have hconst (i : Fin n) : spatialPartial i (fun _ : E n => -e) = fun _ => 0 := by
        funext z
        simp only [spatialPartial,fderiv_const_apply,zero_apply]
      have hzero : laplacian (fun _ : E n => -e) y = 0 := by simp [laplacian,hconst,spatialPartial]
      simpa only [v,cartesian_laplacian_sub (hreg y hy.1) contDiffAt_const,hzero,sub_zero] using hL y hy.1
    have hbd (y) (hy : y ∈ frontier S) : 0 ≤ v y := by
      rcases frontier_inter_subset D (ball (0 : E n) r) hy with hD|hB
      · exact sub_nonneg.mpr ((neg_nonpos.mpr he.le).trans (hwall _ hD.1))
      · have hsphere := frontier_ball_subset_sphere hB.2
        have hs : ‖y‖ = r := by simpa [mem_sphere,dist_zero_right] using hsphere
        exact sub_nonneg.mpr (le_of_lt (hr r hrR y hs hB.1))
    have hxS : x ∈ S := ⟨hin,by simpa [mem_ball,dist_zero_right] using hrx⟩
    have hv := bounded_vacuum_minimum (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
      hC hD hV hbd x (subset_closure hxS)
    dsimp only [v,e] at hv
    linarith
  · exact hn.not_ge (hwall x (ho.frontier_eq.symm ▸ ⟨hx,hin⟩))

end Cowling
