module

public import Cowling.ClassicalParabolicModulus

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling

/-- Reflecting the displacement parallel to the chord and coupling the four
perpendicular displacements synchronously gives a bound on the two
diffusion terms at a spatial contact. -/
theorem reflected_contact_laplacians {u : E 5 → ℝ} {x y : E 5} {δ M a b L : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (hM : 0 ≤ M)
    (hr : 0 < ‖x-y‖) (hδ : ‖x-y‖ < δ) (h₁ : δ ≤ 1) (hL : 0 ≤ L) (lip : |a-b| ≤ L*‖x-y‖)
    (hm : IsLocalMax (fun z : E 5 × E 5 => u z.1-u z.2-M*parabolicModulus δ ‖z.1-z.2‖) (x,y)) :
    a^2*laplacian u x-b^2*laplacian u y ≤ M*(-2*(a+b)^2+16*δ*L^2) := by
  let r := ‖x-y‖
  let e := r⁻¹ • (x-y)
  have he : ‖e‖ = 1 := by rw [show ‖e‖ = |r⁻¹| * r from norm_smul ..,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hxy : x-y = r • e := by dsimp only [e]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let S := EuclideanSpace.basisFun (Fin 5) ℝ
  let R := (ℝ ∙ (S 0-e))ᗮ.reflection
  let B := S.map R
  have b₀ : B 0 = e := Submodule.reflection_sub ((S.orthonormal.norm_eq_one 0).trans he.symm)
  let H (z : E 5) (i : Fin 5) := fderiv ℝ (fderiv ℝ u) z (B i) (B i)
  let J (i : Fin 5) := a^2*H x i-b^2*H y i
  have trace (z : E 5) (hz : ContDiffAt ℝ 2 u z) : laplacian u z = ∑ i, H z i := by
    rw [cartesian_laplacian_in_basis hz B]
    exact Finset.sum_congr rfl (fun i _ => (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜 := ℝ) u z (B i) (B i)).symm)
  have first : J 0 ≤ -2*M*(a+b)^2 := by
    simpa only [J,H,b₀] using parabolic_longitudinal_contact hx hy hr he hxy hm a b
  have rest (i : Fin 4) : J i.succ ≤ M*(4*δ)*L^2 := by
    have oi : inner ℝ (x-y) (B i.succ) = 0 := by
      rw [hxy,←b₀,real_inner_smul_left,B.orthonormal.inner_eq_zero (Fin.succ_ne_zero i).symm,mul_zero]
    have h := parabolic_transverse_contact hx hy hM hr hδ (B.orthonormal.norm_eq_one _) oi hm a b
    have sq : (a-b)^2 ≤ (L*r)^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL hr.le)).mpr lip
    have slope : (a-b)^2/r ≤ L^2 := by
      apply (div_le_iff₀ hr).mpr
      have r₁ : r ≤ 1 := hδ.le.trans h₁
      have := mul_le_mul_of_nonneg_left r₁ (mul_nonneg (sq_nonneg L) hr.le)
      nlinarith only [sq,this]
    exact h.trans ((by ring : M*(4*δ)*(a-b)^2/r = M*(4*δ)*((a-b)^2/r)).le.trans
      (mul_le_mul_of_nonneg_left slope (mul_nonneg hM (by linarith only [hr,hδ]))))
  rw [trace x hx,trace y hy,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  change ∑ i, J i ≤ _
  rw [Fin.sum_univ_succ]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rest i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [first,hs]

/-- The two-point maximum is incompatible with the parabolic equation when
the chosen radius is small relative to ellipticity and the drift and
diffusivity bounds. Only the values of the forcing enter this estimate. -/
theorem parabolic_contact_contradiction {u : E 5 → ℝ} {x y : E 5} {α δ M P B L η₁ η₂ t₁ t₂ : ℝ} {v₁ v₂ : E 5}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (hM : 0 < M) (hP : 2*P ≤ M*α)
    (hα : 0 < α) (hB : 0 ≤ B) (hL : 0 ≤ L) (ell₁ : α ≤ η₁) (ell₂ : α ≤ η₂)
    (hr : 0 < ‖x-y‖) (hδ : ‖x-y‖ < δ) (h₁ : δ ≤ 1) (small : δ*(16*L^2+8*B) ≤ α)
    (lip : |Real.sqrt η₁-Real.sqrt η₂| ≤ L*‖x-y‖) (hb₁ : ‖v₁‖ ≤ B) (hb₂ : ‖v₂‖ ≤ B)
    (res₁ : |t₁-η₁*laplacian u x-inner ℝ v₁ (gradient u x)| ≤ P)
    (res₂ : |t₂-η₂*laplacian u y-inner ℝ v₂ (gradient u y)| ≤ P)
    (tm : 0 ≤ t₁-t₂)
    (hm : IsLocalMax (fun z : E 5 × E 5 => u z.1-u z.2-M*parabolicModulus δ ‖z.1-z.2‖) (x,y)) : False := by
  let a := Real.sqrt η₁
  let b := Real.sqrt η₂
  have a₂ : a^2 = η₁ := Real.sq_sqrt (hα.le.trans ell₁)
  have b₂ : b^2 = η₂ := Real.sq_sqrt (hα.le.trans ell₂)
  have sum : 2*α ≤ (a+b)^2 := by
    nlinarith only [ell₁,ell₂,a₂,b₂,mul_nonneg (Real.sqrt_nonneg η₁) (Real.sqrt_nonneg η₂)]
  have H := reflected_contact_laplacians hx hy hM.le hr hδ h₁ hL lip hm
  change a^2*laplacian u x-b^2*laplacian u y ≤ _ at H
  rw [a₂,b₂] at H
  have gr := parabolic_contact_gradients hM.le hδ (hx.differentiableAt (by decide)) (hy.differentiableAt (by decide)) hm
  have drift₁ := (abs_real_inner_le_norm v₁ (gradient u x)).trans (mul_le_mul hb₁ gr.1 (norm_nonneg _) hB)
  have drift₂ := (abs_real_inner_le_norm v₂ (gradient u y)).trans (mul_le_mul hb₂ gr.2 (norm_nonneg _) hB)
  have dd := add_le_add (le_abs_self _ |>.trans drift₁) (neg_le_abs _ |>.trans drift₂)
  have rr := add_le_add (abs_le.mp res₁).2 (neg_le_neg (abs_le.mp res₂).1)
  change _ ≤ M*(-2*(a+b)^2+16*δ*L^2) at H
  nlinarith only [H,dd,rr,tm,hP,mul_le_mul_of_nonneg_left small hM.le,
    mul_le_mul_of_nonneg_left sum hM.le,mul_pos hM hα]

end Cowling
