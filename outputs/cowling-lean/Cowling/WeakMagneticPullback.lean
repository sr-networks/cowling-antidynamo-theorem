module

public import Cowling.WeakInteriorExtension
public import Cowling.WeakEnergyAmpere

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- A magnetic field is pulled back here as a differential one-form. Its
circulation along a curve therefore uses the derivative of the deformation. -/
def magneticPullback (g f : E 3 → E 3) (x : E 3) : E 3 :=
  WithLp.toLp 2 (fun i => ∑ k : Fin 3, spatialPartial i (fun y => g y k) x * f (g x) k)

theorem magneticPullback_smooth {g f : E 3 → E 3} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (magneticPullback g f) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun x => ∑ k : Fin 3, spatialPartial i (fun y => g y k) x * f (g x) k)
  apply ContDiff.sum
  intro k _
  exact (smooth_partial ((EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).contDiff.comp hg) i).mul
    ((EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).contDiff.comp (hf.comp hg))

/-- Pairing the pullback with a vector transports that vector by the derivative. -/
theorem magneticPullback_inner {g : E 3 → E 3} (hg : Differentiable ℝ g) (f : E 3 → E 3) (x v : E 3) :
    inner ℝ v (magneticPullback g f x) = inner ℝ (fderiv ℝ g x v) (f (g x)) := by
  let P (k : Fin 3) := (EuclideanSpace.proj k : E 3 →L[ℝ] ℝ)
  have hp (i k : Fin 3) : spatialPartial i (fun y => g y k) x =
      P k (fderiv ℝ g x (cartesianBasis i)) := by
    change fderiv ℝ ((P k) ∘ g) x _ = _
    rw [fderiv_comp _ (P k).differentiableAt (hg x),(P k).fderiv]; rfl
  rw [inner_eq_dot,inner_eq_dot]
  unfold dot
  change (∑ i : Fin 3, v i*(∑ k : Fin 3, spatialPartial i (fun y => g y k) x*f (g x) k)) =
    ∑ k : Fin 3, P k (fderiv ℝ g x v)*f (g x) k
  simp_rw [hp,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h := cartesian_linear_apply ((P k).comp (fderiv ℝ g x)) v
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- If the deformation differs from the identity by a small Lipschitz field,
the one-form correction is small relative to the field at the displaced point. -/
theorem magneticPullback_error {V : E 3 → E 3} (hV : Differentiable ℝ V) {d : NNReal}
    (hL : LipschitzWith d V) (f : E 3 → E 3) (x : E 3) :
    ‖magneticPullback (fun y => y+V y) f x - f (x+V x)‖ ≤ (d:ℝ)*‖f (x+V x)‖ := by
  let g := fun y : E 3 => y+V y
  let e := magneticPullback g f x-f (g x)
  have hg : Differentiable ℝ g := differentiable_id.add hV
  have h (v : E 3) : inner ℝ v e = inner ℝ (fderiv ℝ V x v) (f (g x)) := by
    change inner ℝ v (_-_) = _
    rw [inner_sub_right,magneticPullback_inner hg]
    have hd : fderiv ℝ g x = ContinuousLinearMap.id ℝ (E 3) + fderiv ℝ V x :=
      ((hasFDerivAt_id x).add (hV x).hasFDerivAt).fderiv
    simp [hd,inner_add_left]
  change ‖e‖ ≤ _
  by_cases he : ‖e‖ = 0
  · rw [he]; positivity
  apply (le_of_mul_le_mul_left (a := ‖e‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)))
  calc
    ‖e‖*‖e‖ = inner ℝ e e := by rw [real_inner_self_eq_norm_sq,pow_two]
    _ ≤ ‖fderiv ℝ V x e‖*‖f (g x)‖ := (h e) ▸ real_inner_le_norm _ _
    _ ≤ ((d:ℝ)*‖e‖)*‖f (g x)‖ := mul_le_mul_of_nonneg_right
      (((fderiv ℝ V x).le_opNorm e).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by dsimp only [g]; ring

theorem smooth_mixed_partials {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E 3) (i j : Fin 3) :
    spatialPartial i (spatialPartial j f) x = spatialPartial j (spatialPartial i f) x := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  change (fderiv ℝ (fun y => fderiv ℝ f y (cartesianBasis j)) x) (cartesianBasis i) =
    (fderiv ℝ (fun y => fderiv ℝ f y (cartesianBasis i)) x) (cartesianBasis j)
  simp only [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,
    ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact hs _ _

/-- A curl-free field has a symmetric matrix of Cartesian derivatives. -/
theorem partial_symmetry_of_curl_zero {f : E 3 → E 3} {x : E 3} (hz : curl3 f x = 0) (i j : Fin 3) :
    spatialPartial i (fun y => f y j) x = spatialPartial j (fun y => f y i) x := by
  have h0 := sub_eq_zero.mp (congrArg (fun u : E 3 => u 0) hz)
  have h1 := sub_eq_zero.mp (congrArg (fun u : E 3 => u 1) hz)
  have h2 := sub_eq_zero.mp (congrArg (fun u : E 3 => u 2) hz)
  fin_cases i <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h0.symm | exact h1.symm | exact h2.symm

/-- The pullback has zero curl wherever the original smooth field has zero
curl at the image point. This holds for arbitrary smooth deformations. -/
theorem curl_magneticPullback_zero {g f : E 3 → E 3} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    {x : E 3} (hz : curl3 f (g x) = 0) : curl3 (magneticPullback g f) x = 0 := by
  let P (k : Fin 3) := (EuclideanSpace.proj k : E 3 →L[ℝ] ℝ)
  let G := fun (k : Fin 3) (y : E 3) => g y k
  let F := fun (k : Fin 3) (y : E 3) => f y k
  have hG (k) : ContDiff ℝ ∞ (G k) := (P k).contDiff.comp hg
  have hF (k) : ContDiff ℝ ∞ (F k) := (P k).contDiff.comp hf
  let a := fun i k => spatialPartial i (G k) x
  let b := fun i k => spatialPartial i (F k) (g x)
  have hs (i k) : b i k = b k i := partial_symmetry_of_curl_zero hz i k
  have hcomp (i k) : spatialPartial i ((F k) ∘ g) x = ∑ l : Fin 3, a i l*b l k := by
    rw [spatialPartial,fderiv_comp _ ((hF k).differentiable (by simp) _) (hg.differentiable (by simp) _),ContinuousLinearMap.comp_apply,
      cartesian_linear_apply]
    apply Finset.sum_congr rfl
    intro l _
    change _ = fderiv ℝ ((P l) ∘ g) x (cartesianBasis i) * _
    rw [fderiv_comp _ (P l).differentiableAt (hg.differentiable (by simp) _),(P l).fderiv]
    rfl
  have hpart (i j : Fin 3) : spatialPartial i (fun y => magneticPullback g f y j) x =
      (∑ k : Fin 3, ∑ l : Fin 3, a j k*(a i l*b l k))+
        ∑ k : Fin 3, F k (g x)*spatialPartial i (spatialPartial j (G k)) x := by
    let T := fun k y => spatialPartial j (G k) y*((F k) ∘ g) y
    have hT k : ContDiff ℝ ∞ (T k) := (smooth_partial (hG k) j).mul ((hF k).comp hg)
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => ((hT k).differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (fun y => ∑ k : Fin 3, T k y) x (cartesianBasis i) = _
    rw [hsum.fderiv,sum_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change spatialPartial i (fun y => spatialPartial j (G k) y*((F k) ∘ g) y) x = _
    rw [partial_mul ((smooth_partial (hG k) j).differentiable (by simp) x)
      (((hF k).comp hg).differentiable (by simp) x),hcomp,Finset.mul_sum]
    rfl
  have hsym (i j : Fin 3) : spatialPartial i (fun y => magneticPullback g f y j) x =
      spatialPartial j (fun y => magneticPullback g f y i) x := by
    rw [hpart,hpart,Finset.sum_comm (f := fun k l => a j k*(a i l*b l k))]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_congr rfl (fun k _ => by rw [hs l k]; ring)
    · exact Finset.sum_congr rfl (fun k _ => by rw [smooth_mixed_partials (hG k) x i j])
  ext k
  fin_cases k
  · exact sub_eq_zero.mpr (hsym 1 2)
  · exact sub_eq_zero.mpr (hsym 2 0)
  · exact sub_eq_zero.mpr (hsym 0 1)

end Cowling.Weak
