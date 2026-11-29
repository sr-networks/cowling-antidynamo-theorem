module

public import Cowling.ClassicalVacuumVolumeTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A regular defining function for a bounded conductor can be chosen
identically one outside a compact set. -/
theorem smooth_wall_defining_function_at_infinity {n : ℕ} {G : Set (E n)}
    (ho : IsOpen G) (hw : SmoothBoundary G) (hb : Bornology.IsBounded G) :
    ∃ (ρ : RegularWallFunction G) (K : Set (E n)), IsCompact K ∧ ∀ x ∉ K, ρ.value x = 1 := by
  obtain ⟨ρ⟩ := smooth_wall_global_defining_function ho hw hb
  obtain ⟨R,hR,hbound⟩ := hb.closure.exists_pos_norm_le
  let β : ContDiffBump (0 : E n) := ⟨R+1,R+2,by linarith,by linarith⟩
  let f (x : E n) := β x*ρ.value x+(1-β x)
  have hf : ContDiff ℝ ∞ f := (β.contDiff.mul ρ.smooth).add (contDiff_const.sub β.contDiff)
  have he {x : E n} (hx : x ∈ closure G) : f =ᶠ[𝓝 x] ρ.value := by
    have hi : x ∈ ball (0 : E n) (R+1) := by rw [mem_ball,dist_zero_right]; linarith only [hbound x hx]
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy
    simp [f,β.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hp {x : E n} (hx : x ∉ closure G) : 0 < f x := by
    have hρ := lt_of_not_ge (fun h => hx ((ρ.closed_inside ho x).mpr h))
    by_cases hz : β x = 0
    · simp [f,hz]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne β.nonneg (Ne.symm hz)) hρ) (sub_nonneg.mpr β.le_one)
  have hin (x : E n) : x ∈ G ↔ f x < 0 := by
    by_cases hx : x ∈ closure G
    · rw [(he hx).eq_of_nhds]; exact ρ.inside x
    · exact ⟨fun hg => (hx (subset_closure hg)).elim,fun h => ((hp hx).not_gt h).elim⟩
  have hwall (x : E n) : x ∈ frontier G ↔ f x = 0 := by
    by_cases hx : x ∈ closure G
    · rw [(he hx).eq_of_nhds]; exact ρ.wall x
    · exact ⟨fun hg => (hx (frontier_subset_closure hg)).elim,fun h => ((hp hx).ne' h).elim⟩
  refine ⟨⟨f,hf,hin,hwall,fun x hx => fun hz => ρ.regular x hx (((he (frontier_subset_closure hx)).fderiv_eq (𝕜 := ℝ)).symm.trans hz)⟩,
    tsupport (β : E n → ℝ),β.hasCompactSupport,?_⟩
  intro x hx
  change β x*ρ.value x+(1-β x) = 1
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The defining gradient is bounded below on the portion of a compact set
where the defining value is sufficiently close to zero, on either side. -/
theorem RegularWallFunction.compact_gradient_collar {n : ℕ} {G K : Set (E n)} (ρ : RegularWallFunction G)
    (hK : IsCompact K) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, |ρ.value x| ≤ m → m ≤ ‖gradient ρ.value x‖ := by
  let g (x : E n) := |ρ.value x|+‖gradient ρ.value x‖
  have hc : Continuous g := ρ.smooth.continuous.abs.add (cartesian_gradient_smooth ρ.smooth).continuous.norm
  have hg (x : E n) : 0 < g x := by
    by_cases h : ρ.value x = 0
    · have hn : gradient ρ.value x ≠ 0 := fun hz => ρ.regular x ((ρ.wall x).mpr h) (by rw [←cartesian_gradient_dual,hz,map_zero])
      simpa only [g,h,abs_zero,zero_add] using norm_pos_iff.mpr hn
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (norm_nonneg _)
  obtain ⟨b,hb,hlo⟩ := hK.exists_forall_le' hc.continuousOn (fun x _ => hg x)
  refine ⟨b/2,half_pos hb,?_⟩
  intro x hx hs
  have h : b ≤ |ρ.value x|+‖gradient ρ.value x‖ := hlo x hx
  linarith

/-- The flat cutoff of a defining function has explicit gradient magnitude
and Laplacian, including at and beyond the outer edge of the collar. -/
theorem vacuum_collar_derivatives {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G) (δ : ℝ) (x : E n) :
    let s := δ-ρ.value x
    let h (y : E n) := expNegInvGlue (δ-ρ.value y)
    ‖gradient h x‖ = s⁻¹^2*expNegInvGlue s*‖gradient ρ.value x‖ ∧
      laplacian h x = s⁻¹^2*(s⁻¹^2-2*s⁻¹)*expNegInvGlue s*‖gradient ρ.value x‖^2-
        (s⁻¹^2*expNegInvGlue s)*laplacian ρ.value x := by
  intro s h
  let f (y : E n) := δ-ρ.value y
  have hρ : ContDiffAt ℝ 2 ρ.value x := ρ.smooth.contDiffAt.of_le (by simp)
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_const.sub hρ
  have hg : gradient f x = -gradient ρ.value x := by
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    rw [map_neg,cartesian_gradient_dual,cartesian_gradient_dual]
    simpa only [fderiv_const_apply,zero_sub] using
      (fderiv_fun_sub (f := fun _ : E n => δ) (g := ρ.value) (differentiableAt_const δ) (hρ.differentiableAt (by decide)) (𝕜 := ℝ))
  have hgh : gradient h x = (s⁻¹^2*expNegInvGlue s) • gradient f x := by
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    rw [map_smul,cartesian_gradient_dual,cartesian_gradient_dual]
    exact ((vacuum_cutoff_derivatives s).1.comp_hasFDerivAt x (hf.differentiableAt (by decide)).hasFDerivAt).fderiv
  constructor
  · rw [hgh,norm_smul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg s)),hg,norm_neg]
  · change laplacian (expNegInvGlue ∘ f) x = _
    rw [cartesian_laplacian_scalar_comp hf (fun v => (vacuum_cutoff_derivatives v).1) (vacuum_cutoff_derivatives s).2,hg,norm_neg,
      show laplacian f x = _ from cartesian_laplacian_sub (f := fun _ => δ) contDiffAt_const hρ,cartesian_laplacian_constant]
    dsimp only [f,s]
    ring

/-- A smooth compact collar test takes its positive maximum on the wall.
In the vacuum its Laplacian dominates the size of its gradient and is
strictly positive wherever the test takes its wall value. -/
theorem smooth_vacuum_volume_collar {G : Set (E 5)} (ho : IsOpen G) (hw : SmoothBoundary G) (hb : Bornology.IsBounded G) :
    ∃ (T : ℝ) (h : E 5 → ℝ), 0 < T ∧ ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x ∈ frontier G, h x = T) ∧ ∀ x ∈ Gᶜ, h x ≤ T ∧ ‖gradient h x‖ ≤ laplacian h x ∧
        (h x = T → 0 < laplacian h x) := by
  obtain ⟨ρ,K,hK,hfar⟩ := smooth_wall_defining_function_at_infinity ho hw hb
  obtain ⟨m,hm,hcollar⟩ := ρ.compact_gradient_collar hK
  have hΔ : Continuous (laplacian ρ.value) := continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt (ρ.smooth.contDiffAt.of_le (by simp)))
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hΔ.continuousOn
  obtain ⟨b,hb'⟩ := hK.exists_bound_of_continuousOn (cartesian_gradient_smooth ρ.smooth).continuous.continuousOn
  let M := |a|+|b|+1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := min (1/4 : ℝ) (min m (m^2/(2*M)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hm (by positivity))
  have hδ₁ : δ ≤ 1/4 := min_le_left ..
  have hδm : δ ≤ m := (min_le_right ..).trans (min_le_left ..)
  have hδM : δ*(2*M) ≤ m^2 := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  let T := expNegInvGlue δ
  let h (x : E 5) := expNegInvGlue (δ-ρ.value x)
  have hT : 0 < T := expNegInvGlue.pos_of_pos hδ
  have hc : ContDiff ℝ ∞ h := expNegInvGlue.contDiff.comp (contDiff_const.sub ρ.smooth)
  have hk : HasCompactSupport h := hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
    by_contra hn; apply hx; change expNegInvGlue (δ-ρ.value x) = 0
    rw [hfar x hn]; exact expNegInvGlue.zero_of_nonpos (by linarith only [hδ₁])) hK.isClosed)
  refine ⟨T,h,hT,hc,hk,fun x hx => by simp only [h,T,(ρ.wall x).mp hx,sub_zero],?_⟩
  intro x hx
  let s := δ-ρ.value x
  let d := ‖gradient ρ.value x‖
  have hn : 0 ≤ ρ.value x := le_of_not_gt (fun hz => hx ((ρ.inside x).mpr hz))
  have hsδ : s ≤ δ := sub_le_self _ hn
  have he := vacuum_collar_derivatives ρ δ x
  change ‖gradient h x‖ = s⁻¹^2*expNegInvGlue s*d ∧ laplacian h x =
    s⁻¹^2*(s⁻¹^2-2*s⁻¹)*expNegInvGlue s*d^2-(s⁻¹^2*expNegInvGlue s)*laplacian ρ.value x at he
  refine ⟨expNegInvGlue.monotone hsδ,?_⟩
  by_cases hs : 0 < s
  · have hxK : x ∈ K := by
      by_contra hh
      change 0 < δ-ρ.value x at hs
      rw [hfar x hh] at hs
      linarith only [hs,hδ₁]
    have md : m ≤ d := hcollar x hxK (by rw [abs_of_nonneg hn]; exact le_trans (by change 0 < δ-ρ.value x at hs; linarith) hδm)
    have hcoef : laplacian ρ.value x+d+1 ≤ M := by
      have ha' := (le_abs_self (laplacian ρ.value x)).trans ((ha x hxK).trans (le_abs_self a))
      have hb'' := (hb' x hxK).trans (le_abs_self b)
      dsimp only [M,d]
      linarith only [ha',hb'']
    have hbound : s^2*(laplacian ρ.value x+d+1) ≤ (1-2*s)*d^2 := by
      have hsq : s^2 ≤ δ := le_trans (by nlinarith only [mul_nonneg hs.le (show 0 ≤ 1-s by linarith only [hsδ,hδ₁])]) hsδ
      have h₁ := mul_le_mul_of_nonneg_left hcoef (sq_nonneg s)
      have h₂ := mul_le_mul_of_nonneg_right hsq hM.le
      have h₃ := (sq_le_sq₀ hm.le (norm_nonneg _)).mpr md
      have h₄ := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-2*s by linarith only [hsδ,hδ₁]) (sq_nonneg d)
      linarith only [h₁,h₂,h₃,h₄,hδM]
    have hh : (s⁻¹^2*expNegInvGlue s)*(d+1) ≤ laplacian h x := by
      have hs' : laplacian ρ.value x+d+1 ≤ (s⁻¹^2-2*s⁻¹)*d^2 := by
        apply (mul_le_mul_iff_of_pos_left (a := s^2) (sq_pos_of_pos hs)).mp
        convert hbound using 1
        field_simp
      rw [he.2]
      have H := mul_le_mul_of_nonneg_left hs' (mul_nonneg (sq_nonneg (s⁻¹)) (expNegInvGlue.nonneg s))
      linarith only [H]
    have hpp := mul_pos (sq_pos_of_pos (inv_pos.mpr hs)) (expNegInvGlue.pos_of_pos hs)
    rw [he.1]
    constructor
    · linarith only [hh,hpp]
    · intro _
      exact lt_of_lt_of_le (mul_pos hpp (by dsimp [d]; positivity)) hh
  · have hz := expNegInvGlue.zero_of_nonpos (le_of_not_gt hs)
    change h x = 0 at hz
    have hzero : expNegInvGlue s = 0 := hz
    rw [hzero] at he
    simp only [mul_zero,zero_mul,sub_zero] at he
    exact ⟨le_of_eq (he.1.trans he.2.symm),fun ht => (hT.ne' (ht.symm.trans hz)).elim⟩

end Cowling
