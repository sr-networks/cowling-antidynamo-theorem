module

public import Cowling.ClassicalVacuumWallEnergy
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The differential of a scalar that vanishes locally on a regular wall
annihilates each vector tangent to the wall. -/
theorem RegularWallFunction.wall_tangent_derivative {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (y : ↥(frontier G)) {f : E n → ℝ} (hf : ContDiffAt ℝ 1 f y) (hz : f =ᶠ[𝓝[frontier G] (y : E n)] fun _ => 0)
    {v : E n} (hv : fderiv ℝ ρ.value y v = 0) : fderiv ℝ f y v = 0 := by
  have hy : ρ.value y = 0 := (ρ.wall y).mp y.property
  have he : {x | ρ.value x = ρ.value y} = frontier G := by ext x; simpa [hy] using (ρ.wall x).symm
  have hextr : IsLocalExtrOn f {x | ρ.value x = ρ.value y} y := by
    rw [he]
    exact Or.inl (hz.mono (fun x hx => le_of_eq ((hz.self_of_nhdsWithin y.property).trans hx.symm)))
  obtain ⟨a,b,hab,hlin⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d (ρ.smooth.contDiffAt.hasStrictFDerivAt (by simp))
    (hf.hasStrictFDerivAt (by decide))
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [zero_smul,add_zero,smul_eq_zero] at hlin
    exact (hlin.elim (fun ha => hab (by simp [ha])) (ρ.regular y y.property))
  have h := congrArg (fun L : E n →L[ℝ] ℝ => L v) hlin
  simp only [add_apply,smul_apply,smul_eq_mul,hv,mul_zero,zero_add,zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left hb

/-- The Hessian jump across a wall with matching first derivatives is the
jump in the Laplacian times the orthogonal projection onto the normal.
The identity is bilinear and includes all tangential and mixed entries. -/
theorem smooth_wall_hessian_jump {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G} (ρ : RegularWallFunction G)
    (y : ↥(frontier G)) {u v : E n → ℝ} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y)
    (he : fderiv ℝ u =ᶠ[𝓝[frontier G] (y : E n)] fderiv ℝ v) (a b : E n) :
    let N := smoothWallNormal hw y
    fderiv ℝ (fderiv ℝ u) y a b-fderiv ℝ (fderiv ℝ v) y a b =
      (laplacian u y-laplacian v y)*inner ℝ N a*inner ℝ N b := by
  intro N
  let S := fderiv ℝ (fderiv ℝ u) y-fderiv ℝ (fderiv ℝ v) y
  have hs (l r : E n) : S l r = S r l := by
    change fderiv ℝ (fderiv ℝ u) y l r-fderiv ℝ (fderiv ℝ v) y l r = _
    rw [hu.isSymmSndFDerivAt (by simp) l r,hv.isSymmSndFDerivAt (by simp) l r]
    rfl
  have hN : ‖N‖ = 1 := (smooth_wall_normal_ray hw y).1
  have hρ : ∀ t : E n, fderiv ℝ ρ.value y t = ‖gradient ρ.value y‖*inner ℝ N t := by
    intro t
    have hnorm : ‖gradient ρ.value y‖ ≠ 0 := fun he => ρ.regular y y.property (by
      rw [←cartesian_gradient_dual,norm_eq_zero.mp he,map_zero])
    change _ = ‖gradient ρ.value y‖*inner ℝ (smoothWallNormal hw y) t
    rw [←ρ.normal_eq hw y,definingUnitNormal,real_inner_smul_left,←mul_assoc,mul_inv_cancel₀ hnorm,one_mul,
      ←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply]
  have htan {d : E n} (hd : inner ℝ N d = 0) (r : E n) : S d r = 0 := by
    let f (x : E n) := (fderiv ℝ u x-fderiv ℝ v x) r
    have hdu := hu.fderiv_right (m := 1) (by decide)
    have hdv := hv.fderiv_right (m := 1) (by decide)
    have hf : ContDiffAt ℝ 1 f y := (hdu.sub hdv).clm_apply contDiffAt_const
    have h0 : f =ᶠ[𝓝[frontier G] (y : E n)] fun _ => 0 := he.mono (fun x hx => by simp [f,hx])
    have hh := ρ.wall_tangent_derivative y hf h0 (v := d) (by rw [hρ,hd,mul_zero])
    change fderiv ℝ (fun x => (fderiv ℝ u x-fderiv ℝ v x) r) y d = 0 at hh
    rw [fderiv_clm_apply (hdu.sub hdv).differentiableAt_one (differentiableAt_const _),
      fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add] at hh
    simpa only [S,ContinuousLinearMap.flip_apply,fderiv_fun_sub hdu.differentiableAt_one hdv.differentiableAt_one] using hh
  have left (l r : E n) : S l r = inner ℝ N l*S N r := by
    have h := htan (d := l-inner ℝ N l • N) (by rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hN]; ring) r
    simpa only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,sub_eq_zero] using h
  have both (l r : E n) : S l r = S N N*inner ℝ N l*inner ℝ N r := by rw [left l r,hs N r,left r N]; ring
  let e (i : Fin n) := EuclideanSpace.single i (1:ℝ)
  have hdiag (f : E n → ℝ) (hf : ContDiffAt ℝ 2 f y) (i : Fin n) :
      spatialPartial i (spatialPartial i f) y = fderiv ℝ (fderiv ℝ f) y (e i) (e i) := by
    change (fderiv ℝ (fun x => (fderiv ℝ f x) (e i)) y) (e i) = _
    rw [fderiv_clm_apply (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one (differentiableAt_const _),
      fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  have htr : laplacian u y-laplacian v y = S N N := calc
    _ = ∑ i, S (e i) (e i) := by simp only [laplacian,←Finset.sum_sub_distrib,hdiag u hu,hdiag v hv]; rfl
    _ = S N N*(∑ i : Fin n, (N i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [both (e i) (e i)]
      simp [e,EuclideanSpace.inner_single_right,pow_two,mul_assoc]
    _ = _ := by rw [←EuclideanSpace.real_norm_sq_eq,hN]; ring
  rw [htr]
  exact both a b

/-- Differentiating the advective and zeroth-order terms on opposite
sides of a wall leaves one jump, the normal velocity times the Laplacian jump. -/
theorem smooth_wall_transport_jump {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G} (ρ : RegularWallFunction G)
    (y : ↥(frontier G)) {u v a : E n → ℝ} {V : E n → E n}
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) (hau : DifferentiableAt ℝ a y)
    (hV : DifferentiableAt ℝ V y) (h0 : u y = v y)
    (he : fderiv ℝ u =ᶠ[𝓝[frontier G] (y : E n)] fderiv ℝ v) :
    let N := smoothWallNormal hw y
    let P (f : E n → ℝ) (x : E n) := fderiv ℝ f x (V x)+2*a x*f x
    fderiv ℝ (P u) y N - fderiv ℝ (P v) y N = inner ℝ N (V y)*(laplacian u y-laplacian v y) := by
  intro N P
  have derivP (f : E n → ℝ) (hf : ContDiffAt ℝ 2 f y) :
      fderiv ℝ (P f) y N = fderiv ℝ (fderiv ℝ f) y N (V y)+fderiv ℝ f y (fderiv ℝ V y N)+
        (2*a y*fderiv ℝ f y N+2*f y*fderiv ℝ a y N) := by
    have h₁ := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
    have h₂ := hf.differentiableAt (by decide)
    change fderiv ℝ (fun x => (fderiv ℝ f x) (V x)+2*a x*f x) y N = _
    rw [fderiv_fun_add (g := fun x => 2*a x*f x) (h₁.clm_apply hV) ((differentiableAt_const (2:ℝ) |>.mul hau).mul h₂),
      fderiv_clm_apply h₁ hV,fderiv_fun_mul (c := fun x => 2*a x) ((differentiableAt_const (2:ℝ)).mul hau) h₂,
      fderiv_fun_mul (differentiableAt_const (2:ℝ)) hau]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      smul_apply,smul_eq_mul,fderiv_const_apply,zero_apply,mul_zero,add_zero]
    ring
  have jump := smooth_wall_hessian_jump (hw := hw) ρ y hu hv he N (V y)
  change _ = _*inner ℝ N N*inner ℝ N (V y) at jump
  rw [real_inner_self_eq_norm_sq,show ‖N‖ = 1 from (smooth_wall_normal_ray hw y).1] at jump
  rw [derivP u hu,derivP v hv,he.self_of_nhdsWithin y.property,h0]
  linarith only [jump]

end Cowling
