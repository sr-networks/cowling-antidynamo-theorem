module

public import Cowling.ClassicalPoloidalFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling
open Weak

/-- This scalar is the radial derivative divided by the radius. The value
on the axis is the second derivative in the first horizontal direction. -/
def liftedRadialDerivative (u : E 5 → ℝ) (z : E 5) :=
  if rhoSquared5 z = 0 then spatialPartial 0 (spatialPartial 0 u) z else radialEuler u z/rhoSquared5 z

/-- All four horizontal derivatives have one radial coefficient. The proof at
the axis uses symmetry in each horizontal coordinate and takes no quotient. -/
theorem lifted_radial_partial {u : E 5 → ℝ} (hs : Axisymmetric5 u) {z : E 5}
    (hd : DifferentiableAt ℝ u z) (i : Fin 4) :
    spatialPartial i.castSucc u z = z i.castSucc*liftedRadialDerivative u z := by
  by_cases hz : rhoSquared5 z = 0
  · have hz' : ∀ j : Fin 4, z j.castSucc = 0 := by
      intro j
      have h := Finset.single_le_sum (f := fun k : Fin 4 => z k.castSucc^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      change _ ≤ rhoSquared5 z at h
      rw [hz] at h
      nlinarith only [h]
    rw [hz' i,zero_mul]
    apply lifted_tangent_derivative hs hd
    · simp [hz']
    · have hi : i.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last i
      simp [EuclideanSpace.single,hi]
  · have hi j := lifted_angular_derivative hs hd i j
    have hsum (j : Fin 4) : z i.castSucc*(z j.castSucc*spatialPartial j.castSucc u z) =
        z j.castSucc^2 * spatialPartial i.castSucc u z := by
      linear_combination z j.castSucc * hi j
    have he : z i.castSucc*radialEuler u z = rhoSquared5 z*spatialPartial i.castSucc u z := by
      simp only [radialEuler,rhoSquared5,Finset.mul_sum,Finset.sum_mul,hsum]
    rw [liftedRadialDerivative,ite_eq_right hz]
    field_simp
    linarith only [he]

theorem lifted_euler_radial {u : E 5 → ℝ} (hs : Axisymmetric5 u) {z : E 5} (hd : DifferentiableAt ℝ u z) :
    radialEuler u z = rhoSquared5 z*liftedRadialDerivative u z := by
  simp only [radialEuler,rhoSquared5,lifted_radial_partial hs hd,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem slice_euler (u : E 5 → ℝ) (x : E 3) :
    radialEuler u (liftPhysical x) = x 0*spatialPartial 0 u (liftPhysical x)+x 1*spatialPartial 1 u (liftPhysical x) := by
  simp [radialEuler,Fin.sum_univ_succ,liftPhysical]

theorem slice_radius (x : E 3) : rhoSquared5 (liftPhysical x) = rhoSquared3 x := by
  simp [rhoSquared5,rhoSquared3,Fin.sum_univ_succ,liftPhysical]

theorem cartesian_partial_mul {n : ℕ} {f g : E n → ℝ} {z : E n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    spatialPartial i (fun y => f y*g y) z = f z*spatialPartial i g z+g z*spatialPartial i f z := by
  simp [spatialPartial,fderiv_fun_mul hf hg]

theorem euler_mul {f g : E 5 → ℝ} {z : E 5} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    radialEuler (fun y => f y*g y) z = f z*radialEuler g z+g z*radialEuler f z := by
  simp only [radialEuler,cartesian_partial_mul hf hg,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- The product rule gives the divergence-form diffusion operator exactly in
terms of the scalar Laplacian, the radial derivative of diffusivity and the
vertical derivatives. The formula uses the same axis convention as the PDE. -/
theorem lifted_diffusion_expansion {η q : E 5 → ℝ} {z : E 5}
    (hs : Axisymmetric5 η) (hη : DifferentiableAt ℝ η z) (hq : ContDiffAt ℝ 2 q z) :
    divergence (fun y => η y • gradient q y) z = η z*laplacian q z+
      liftedRadialDerivative η z*radialEuler q z+spatialPartial 4 η z*spatialPartial 4 q z := by
  have h (i : Fin 5) : spatialPartial i (fun y => (η y • gradient q y) i) z =
      η z * spatialPartial i (spatialPartial i q) z + spatialPartial i q z*spatialPartial i η z :=
    cartesian_partial_mul hη (lifted_partial_differentiableAt hq i) i
  rw [divergence]
  simp only [h,Finset.sum_add_distrib,←Finset.mul_sum,laplacian,add_assoc]
  congr 1
  rw [Fin.sum_univ_castSucc]
  unfold radialEuler
  simp only [lifted_radial_partial hs hη,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro _ _
    ring
  · exact mul_comm ..

/-- The divergence of the lifted meridional velocity has four equal horizontal
zeroth-order contributions, one radial derivative, and the axial derivative. -/
theorem lifted_velocity_divergence (d : PhysicalData) {t : ℝ} {z : E 5}
    (ha : DifferentiableAt ℝ (d.a t) z) :
    divergence (d.liftedVelocity t) z = 4*d.a t z+radialEuler (d.a t) z+spatialPartial 4 (d.vz t) z := by
  have h (i : Fin 4) : spatialPartial i.castSucc (fun y : E 5 => d.a t y*y i.castSucc) z =
      d.a t z+z i.castSucc*spatialPartial i.castSucc (d.a t) z := by
    have hp' : DifferentiableAt ℝ (fun y : E 5 => y i.castSucc) z := (EuclideanSpace.proj i.castSucc : E 5 →L[ℝ] ℝ).differentiableAt
    rw [cartesian_partial_mul ha hp']
    have hp : spatialPartial i.castSucc (fun y : E 5 => y i.castSucc) z = 1 := by
      change (fderiv ℝ (EuclideanSpace.proj i.castSucc : E 5 →L[ℝ] ℝ) z) _ = 1
      rw [(EuclideanSpace.proj i.castSucc : E 5 →L[ℝ] ℝ).hasFDerivAt.fderiv]
      simp [EuclideanSpace.single]
    rw [hp,mul_one]
  have hL (i : Fin 4) : (fun y => d.liftedVelocity t y i.castSucc) = fun y => d.a t y*y i.castSucc := by
    fin_cases i <;> rfl
  rw [divergence,Fin.sum_univ_castSucc]
  simp only [hL,h,Finset.sum_add_distrib]
  simp [radialEuler,PhysicalData.liftedVelocity,Fin.sum_univ_succ]

end Cowling
