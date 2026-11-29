module

public import Cowling.ClassicalVacuumPoissonPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The Cartesian Laplacian of a scalar composition contains one gradient
square and one multiple of the inner scalar's Laplacian. -/
theorem cartesian_laplacian_scalar_comp {n : ℕ} {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) {ψ q : ℝ → ℝ} {a : ℝ}
    (hd : ∀ s, HasDerivAt ψ (q s) s) (hq : HasDerivAt q a (f x)) :
    laplacian (ψ ∘ f) x = a*‖gradient f x‖^2+q (f x)*laplacian f x := by
  have chain {g : ℝ → ℝ} {v t : ℝ} {y : E n} (h : HasDerivAt g v t) (he : f y = t)
      (df : DifferentiableAt ℝ f y) (i : Fin n) :
      spatialPartial i (g ∘ f) y = v*spatialPartial i f y := by
    subst t
    unfold spatialPartial
    rw [(h.comp_hasFDerivAt y df.hasFDerivAt).fderiv,smul_apply,smul_eq_mul]
  have df := hf.differentiableAt (by decide)
  have e (i : Fin n) : spatialPartial i (ψ ∘ f) =ᶠ[𝓝 x] fun y => q (f y)*spatialPartial i f y :=
    (hf.eventually (by decide)).mono (fun y hy => chain (hd (f y)) rfl (hy.differentiableAt (by decide)) i)
  have term (i : Fin n) : spatialPartial i (spatialPartial i (ψ ∘ f)) x =
      a*(spatialPartial i f x)^2+q (f x)*spatialPartial i (spatialPartial i f) x := by
    rw [(cartesian_partial_congr_near (e i) i).eq_of_nhds]
    change spatialPartial i (fun y => (q ∘ f) y*spatialPartial i f y) x = _
    rw [cartesian_partial_mul (f := q ∘ f) (hq.differentiableAt.comp x df)
        ((cartesian_partial_regular hf (m := 1) (by decide) i).differentiableAt_one) i,chain hq rfl df i,Function.comp_apply]
    ring
  simp only [laplacian,term,Finset.sum_add_distrib,←Finset.mul_sum,EuclideanSpace.real_norm_sq_eq]
  rfl

/-- These are the first two scalar derivatives of the flat exponential
cutoff, including at its zero level. -/
theorem vacuum_cutoff_derivatives (s : ℝ) :
    HasDerivAt expNegInvGlue (s⁻¹^2*expNegInvGlue s) s ∧
    HasDerivAt (fun u : ℝ => u⁻¹^2*expNegInvGlue u)
      (s⁻¹^2*(s⁻¹^2-2*s⁻¹)*expNegInvGlue s) s := by
  constructor
  · simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) s
  · simpa only [Polynomial.eval_mul,Polynomial.eval_X_pow,Polynomial.derivative_X_sq,Polynomial.eval_C,
      Polynomial.eval_sub,Polynomial.eval_X] using
      expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X^(2:ℕ) : Polynomial ℝ) s

/-- The radial test is smooth and compactly supported in the ball. A small
positive scale makes it strictly subharmonic away from the center throughout
the open ball. -/
def vacuumVolumeTest (c : E 5) (R k : ℝ) (x : E 5) : ℝ :=
  expNegInvGlue (k*(R^2-‖x-c‖^2))

theorem vacuum_volume_test_smooth (c : E 5) (R k : ℝ) : ContDiff ℝ ∞ (vacuumVolumeTest c R k) :=
  expNegInvGlue.contDiff.comp (contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

theorem vacuum_volume_test_compact (c : E 5) {R k : ℝ} (hR : 0 < R) (hk : 0 < k) :
    HasCompactSupport (vacuumVolumeTest c R k) := by
  apply (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hr : R < ‖x-c‖ := lt_of_not_ge (show ¬ ‖x-c‖ ≤ R from hn)
  exact hx (expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk.le
    (sub_nonpos.mpr ((sq_le_sq₀ hR.le (norm_nonneg _)).mpr hr.le))))

theorem vacuum_volume_test_laplacian (c x : E 5) (R k : ℝ) :
    let s := k*(R^2-‖x-c‖^2)
    laplacian (vacuumVolumeTest c R k) x =
      s⁻¹^2*(s⁻¹^2-2*s⁻¹)*expNegInvGlue s*(4*k^2*‖x-c‖^2)-
        10*k*(s⁻¹^2*expNegInvGlue s) := by
  intro s
  let f (z : E 5) := k*(R^2-‖z-c‖^2)
  have hn : ContDiff ℝ 2 (fun z : E 5 => ‖z-c‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hf : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_const.sub hn)
  have hd := (((hasFDerivAt_id x (𝕜 := ℝ)).sub_const c).norm_sq.const_sub (R^2)).const_mul k
  have hg : gradient f x = (-2*k) • (x-c) := by
    ext i
    change (fderiv ℝ f x) (EuclideanSpace.single i 1) = _
    rw [show fderiv ℝ f x = _ from hd.fderiv]
    simp [innerSL_apply_apply,EuclideanSpace.inner_single_right]
    ring
  have hl : laplacian f x = -(10*k) := by
    rw [show laplacian f x = _ from cartesian_laplacian_const_mul (contDiffAt_const.sub hn.contDiffAt) k,
      cartesian_laplacian_sub contDiffAt_const hn.contDiffAt,cartesian_laplacian_constant,cartesian_laplacian_distance_square]
    push_cast
    ring
  have hgs : ‖gradient f x‖^2 = 4*k^2*‖x-c‖^2 := by
    rw [hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  change laplacian (expNegInvGlue ∘ f) x = _
  rw [cartesian_laplacian_scalar_comp hf.contDiffAt (fun v => (vacuum_cutoff_derivatives v).1)
    (vacuum_cutoff_derivatives (f x)).2,hgs,hl]
  dsimp only [f,s]
  ring

/-- On an annulus separated from the center the compact test has a
nonnegative Laplacian, which is strictly positive before the outer radius. -/
theorem vacuum_volume_test_sign {c x : E 5} {r R k : ℝ} (hr : 0 < r) (hR : 0 < R) (hk : 0 < k)
    (hsmall : k*R^2 ≤ 1/4) (hsep : 10*k*R^4 ≤ r^2) (hx : r ≤ ‖x-c‖) :
    0 ≤ laplacian (vacuumVolumeTest c R k) x ∧
      (‖x-c‖ < R → 0 < laplacian (vacuumVolumeTest c R k) x) := by
  let s := k*(R^2-‖x-c‖^2)
  have he := vacuum_volume_test_laplacian c x R k
  change laplacian (vacuumVolumeTest c R k) x =
    s⁻¹^2*(s⁻¹^2-2*s⁻¹)*expNegInvGlue s*(4*k^2*‖x-c‖^2)-10*k*(s⁻¹^2*expNegInvGlue s) at he
  have hsR : s ≤ k*R^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hk.le
  have hpos (h : ‖x-c‖ < R) : 0 < s := mul_pos hk (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hR.le).mpr h))
  by_cases h : ‖x-c‖ < R
  · have hs := hpos h
    have hz : 0 < 4*k*‖x-c‖^2*(1-2*s)-10*s^2 := by
      have hlo : r^2 ≤ ‖x-c‖^2 := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr hx
      have hmid : 1/2 ≤ 1-2*s := by linarith only [hsR,hsmall]
      have hi := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.le (by positivity)).mpr hsR) (show (0:ℝ) ≤ 10 by norm_num)
      have h₁ := mul_le_mul_of_nonneg_left hsep hk.le
      have h₂ := mul_le_mul_of_nonneg_left hlo hk.le
      have h₃ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 4*k*‖x-c‖^2 by positivity)
      nlinarith only [hi,h₁,h₂,h₃,mul_pos hk (sq_pos_of_pos hr)]
    have heq : laplacian (vacuumVolumeTest c R k) x =
        expNegInvGlue s*k/s^4*(4*k*‖x-c‖^2*(1-2*s)-10*s^2) := by
      rw [he]
      field_simp
    have hp : 0 < laplacian (vacuumVolumeTest c R k) x := heq ▸ mul_pos (div_pos (mul_pos (expNegInvGlue.pos_of_pos hs) hk) (by positivity)) hz
    exact ⟨hp.le,fun _ => hp⟩
  · have hs : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr ((sq_le_sq₀ hR.le (norm_nonneg _)).mpr (le_of_not_gt h)))
    rw [expNegInvGlue.zero_of_nonpos hs] at he
    exact ⟨by simp [he],fun hh => (h hh).elim⟩

/-- Every nonempty open conductor admits a compact smooth scalar whose
Laplacian is nonnegative outside the conductor and strictly positive on
any prescribed compact portion of the vacuum. -/
theorem vacuum_compact_source_test {G K : Set (E 5)} (ho : IsOpen G) (hn : G.Nonempty) (hc : IsCompact K) :
    ∃ F : E 5 → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x ∈ Gᶜ, 0 ≤ laplacian F x) ∧ ∀ x ∈ K ∩ Gᶜ, 0 < laplacian F x := by
  obtain ⟨c,hcG⟩ := hn
  obtain ⟨r,hr,hball⟩ := isOpen_iff.mp ho c hcG
  obtain ⟨b,hb,hbound⟩ := hc.isBounded.exists_pos_norm_le
  let R := b+‖c‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  let k := min (1/(4*R^2)) (r^2/(10*R^4))
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  have h₁ : k*R^2 ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < 4*R^2 by positivity)).mp (min_le_left (1/(4*R^2)) (r^2/(10*R^4)))
    change k*(4*R^2) ≤ 1 at h
    linarith only [h]
  have h₂ : 10*k*R^4 ≤ r^2 := by
    have h := (le_div_iff₀ (show 0 < 10*R^4 by positivity)).mp (min_le_right (1/(4*R^2)) (r^2/(10*R^4)))
    change k*(10*R^4) ≤ r^2 at h
    linarith only [h]
  have hdist {x : E 5} (hx : x ∈ Gᶜ) : r ≤ ‖x-c‖ := le_of_not_gt (fun h => hx (hball (show x ∈ ball c r from h)))
  refine ⟨vacuumVolumeTest c R k,vacuum_volume_test_smooth ..,vacuum_volume_test_compact c hR hk,
    fun x hx => (vacuum_volume_test_sign hr hR hk h₁ h₂ (hdist hx)).1,?_⟩
  intro x hx
  apply (vacuum_volume_test_sign hr hR hk h₁ h₂ (hdist hx.2)).2
  dsimp [R]
  linarith only [norm_sub_le x c,hbound x hx.1]

end Cowling
