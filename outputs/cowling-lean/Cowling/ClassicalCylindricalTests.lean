module

public import Cowling.ClassicalPhysicalCavity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The embedding places a meridional plane at a fixed azimuthal angle.
Its coordinates are signed radius and height. -/
def angleEmbedding (θ : ℝ) : E 2 →L[ℝ] E 3 :=
  (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).smulRight (!₂[Real.cos θ,Real.sin θ,0] : E 3) +
  (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

theorem angle_embedding_apply (θ : ℝ) (p : E 2) :
    angleEmbedding θ p = !₂[p 0*Real.cos θ,p 0*Real.sin θ,p 1] := by
  ext i
  fin_cases i <;> simp [angleEmbedding]

theorem angle_embedding_norm (θ : ℝ) (p : E 2) : ‖angleEmbedding θ p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [angle_embedding_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three,mul_pow]
  linear_combination (p 0)^2*(Real.sin_sq_add_cos_sq θ)

theorem angle_embedding_isometry (θ : ℝ) : Isometry (angleEmbedding θ) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,←map_sub,angle_embedding_norm]

/-- The azimuthal component pairs a Cartesian vector against the angular unit vector. -/
def azimuthComponent (θ : ℝ) (v : E 3) : ℝ := -Real.sin θ*v 0+Real.cos θ*v 1

/-- The radial component pairs a Cartesian vector against the radial unit vector. -/
def radialComponent (θ : ℝ) (v : E 3) : ℝ := Real.cos θ*v 0+Real.sin θ*v 1

/-- Multiplying the azimuthal component by the signed radius gives the
planar compact test in the cylindrical Faraday identity at a fixed angle. -/
def angularFaradayProbe (θ : ℝ) (v : Test (E 3)) : CavityProbe :=
  ⟨fun p => p 0*azimuthComponent θ (v (angleEmbedding θ p)),by
    have h := v.contDiff.comp (angleEmbedding θ).contDiff
    exact (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff.mul
      ((contDiff_const.mul ((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.comp h)).add
        (contDiff_const.mul ((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.comp h))),by
    exact ((v.hasCompactSupport.comp_isClosedEmbedding (angle_embedding_isometry θ).isClosedEmbedding).comp_left
      (g := azimuthComponent θ) (by simp [azimuthComponent])).mul_left,subset_univ _⟩

theorem meridian_coordinate_partial (i j : Fin 2) (p : E 2) :
    spatialPartial i (fun y : E 2 => y j) p = if j = i then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : E 2 →L[ℝ] ℝ) p _ = _
  rw [(EuclideanSpace.proj j : E 2 →L[ℝ] ℝ).hasFDerivAt.fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

set_option maxHeartbeats 600000 in
theorem cylindrical_probe_partials (θ : ℝ) (v : Test (E 3)) (p : E 2) :
    let x := angleEmbedding θ p
    let A := fun i j => spatialPartial i (fun y => v y j) x
    let a := fun j => Real.cos θ*A 0 j + Real.sin θ*A 1 j
    spatialPartial 0 (angularFaradayProbe θ v) p =
      azimuthComponent θ (v x)+p 0*(-Real.sin θ*a 0+Real.cos θ*a 1) ∧
    spatialPartial 1 (angularFaradayProbe θ v) p = p 0*(-Real.sin θ*A 2 0+Real.cos θ*A 2 1) := by
  dsimp only
  let X := angleEmbedding θ
  let A := fun i j => spatialPartial i (fun y => v y j) (X p)
  let u := fun (j : Fin 3) (z : E 2) => v (X z) j
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun y => v y j) (X p) := (coordTest v j).contDiff.differentiable (by simp) (X p)
  have hd' (j : Fin 3) : DifferentiableAt ℝ (u j) p := (hd j).comp p X.differentiableAt
  have hchain (i : Fin 2) (j : Fin 3) : spatialPartial i (u j) p =
      fderiv ℝ (fun y => v y j) (X p) (X (EuclideanSpace.single i 1)) := by
    change fderiv ℝ ((fun y => v y j) ∘ X) p _ = _
    rw [fderiv_comp p (hd j) X.differentiableAt,X.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  have hx : X (EuclideanSpace.single 0 1) =
      Real.cos θ • cartesianBasis 0+Real.sin θ • cartesianBasis 1 := by
    ext i
    fin_cases i <;> simp [X,angle_embedding_apply,cartesianBasis,EuclideanSpace.single]
  have hz : X (EuclideanSpace.single 1 1) = cartesianBasis 2 := by
    ext i
    fin_cases i <;> simp [X,angle_embedding_apply,cartesianBasis,EuclideanSpace.single]
  have h₀ (j : Fin 3) : spatialPartial 0 (u j) p = Real.cos θ*A 0 j+Real.sin θ*A 1 j := by
    rw [hchain,hx,map_add,map_smul,map_smul]; rfl
  have h₁ (j : Fin 3) : spatialPartial 1 (u j) p = A 2 j := by rw [hchain,hz]; rfl
  let a := fun z => -Real.sin θ*u 0 z+Real.cos θ*u 1 z
  have ha : DifferentiableAt ℝ a p := ((hd' 0).const_mul _).add ((hd' 1).const_mul _)
  have hder (i : Fin 2) : spatialPartial i a p =
      -Real.sin θ*spatialPartial i (u 0) p+Real.cos θ*spatialPartial i (u 1) p := by
    unfold a spatialPartial
    simp only [fderiv_fun_add ((hd' 0).const_mul _) ((hd' 1).const_mul _),
      fderiv_fun_mul (differentiableAt_const _) (hd' 0),fderiv_fun_mul (differentiableAt_const _) (hd' 1),
      fderiv_const_apply,smul_zero,add_zero,add_apply,smul_apply,smul_eq_mul]
  have hprod (i : Fin 2) : spatialPartial i (angularFaradayProbe θ v) p =
      p 0*spatialPartial i a p+a p*(if (0 : Fin 2) = i then 1 else 0) :=
    (cartesian_partial_mul (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).differentiableAt ha i).trans
      (by change p 0*spatialPartial i a p+a p*spatialPartial i (fun y : E 2 => y 0) p = _
          rw [meridian_coordinate_partial])
  simp only [hprod,hder,h₀,h₁]
  simp [a,u,A,X,azimuthComponent,add_comm]

/-- The radial and axial discrepancies in the cylindrical curl formula are
angular derivatives. Their integrals around a full circle vanish. -/
def angularWallPrimitive (v : Test (E 3)) (p e : E 2) (θ : ℝ) : ℝ :=
  e 0*v (angleEmbedding θ p) 2 - e 1*radialComponent θ (v (angleEmbedding θ p))

set_option maxHeartbeats 600000 in
theorem angular_wall_derivative (v : Test (E 3)) (p e : E 2) (θ : ℝ) :
    HasDerivAt (angularWallPrimitive v p e)
      (p 0*inner ℝ (angleEmbedding θ e) (curl3 v (angleEmbedding θ p)) +
        inner ℝ e (cavityRotation (gradient (angularFaradayProbe θ v) p))) θ := by
  let X := fun s => angleEmbedding s p
  let u := fun (j : Fin 3) (s : ℝ) => v (X s) j
  let A := fun i j => spatialPartial i (fun y => v y j) (X θ)
  let a := fun (j : Fin 3) => -(p 0*Real.sin θ)*A 0 j+p 0*Real.cos θ*A 1 j
  have hrepr : X = fun s => (p 0*Real.cos s) • cartesianBasis 0 +
      (p 0*Real.sin s) • cartesianBasis 1 + p 1 • cartesianBasis 2 := by
    funext s; ext i; fin_cases i <;> simp [X,angle_embedding_apply,cartesianBasis,EuclideanSpace.single]
  have hX : HasDerivAt X (-(p 0*Real.sin θ) • cartesianBasis 0+(p 0*Real.cos θ) • cartesianBasis 1) θ := by
    rw [hrepr]
    simpa only [mul_neg,Pi.add_apply] using (((((Real.hasDerivAt_cos θ).const_mul (p 0)).smul_const (cartesianBasis 0)).add
      (((Real.hasDerivAt_sin θ).const_mul (p 0)).smul_const (cartesianBasis 1))).add_const (p 1 • cartesianBasis 2))
  have hu (j : Fin 3) : HasDerivAt (u j) (a j) θ := by
    have hd : DifferentiableAt ℝ (fun y => v y j) (X θ) := (coordTest v j).contDiff.differentiable (by simp) (X θ)
    have h := hd.hasFDerivAt.comp_hasDerivAt θ hX
    simpa only [ContinuousLinearMap.map_add,map_smul,smul_eq_mul,Function.comp_def,u,a,A,cartesianBasis,spatialPartial] using h
  have hr := (((Real.hasDerivAt_cos θ).mul (hu 0)).add ((Real.hasDerivAt_sin θ).mul (hu 1)))
  have h := ((hu 2).const_mul (e 0)).sub (hr.const_mul (e 1))
  convert (show HasDerivAt (angularWallPrimitive v p e) _ θ from h) using 1
  obtain ⟨h₀,h₁⟩ := cylindrical_probe_partials θ v p
  have hc : inner ℝ (angleEmbedding θ e) (curl3 v (angleEmbedding θ p)) =
      e 0*Real.cos θ*(A 1 2-A 2 1)+e 0*Real.sin θ*(A 2 0-A 0 2)+e 1*(A 0 1-A 1 0) := by
    rw [angle_embedding_apply θ e,inner_eq_dot,dot,Fin.sum_univ_three]; rfl
  have hg : inner ℝ e (cavityRotation (gradient (angularFaradayProbe θ v) p)) =
      e 0*spatialPartial 1 (angularFaradayProbe θ v) p-e 1*spatialPartial 0 (angularFaradayProbe θ v) p := by
    rw [cavity_rotation_apply,inner_eq_dot,dot,Fin.sum_univ_two,sub_eq_add_neg,←mul_neg]
    rfl
  rw [hc,hg,h₀,h₁]
  change p 0*(e 0*Real.cos θ*(A 1 2-A 2 1)+e 0*Real.sin θ*(A 2 0-A 0 2)+e 1*(A 0 1-A 1 0))+
    (e 0*(p 0*(-Real.sin θ*A 2 0+Real.cos θ*A 2 1))-
     e 1*((-Real.sin θ*u 0 θ+Real.cos θ*u 1 θ)+p 0*(-Real.sin θ*(Real.cos θ*A 0 0+Real.sin θ*A 1 0)+
       Real.cos θ*(Real.cos θ*A 0 1+Real.sin θ*A 1 1)))) = _
  dsimp only [a]
  linear_combination (p 0*e 1*(A 1 0-A 0 1))*(Real.sin_sq_add_cos_sq θ)

end Cowling
