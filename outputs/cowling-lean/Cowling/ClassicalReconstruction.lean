module

public import Cowling.ClassicalFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling

/-- Varying the common horizontal scale and the height separately
parametrizes the two derivatives in the classical physical reconstruction. -/
def meridianSlicePoint (x : E 3) (k z : ℝ) : E 5 :=
  k • (x 0 • EuclideanSpace.single 0 (1:ℝ)+x 1 • EuclideanSpace.single 1 (1:ℝ))+
    z • EuclideanSpace.single 4 (1:ℝ)

theorem meridianSlicePoint_coords (x : E 3) (k z : ℝ) :
    meridianSlicePoint x k z = !₂[k*x 0,k*x 1,0,0,z] := by
  ext i
  fin_cases i <;> simp [meridianSlicePoint]

theorem meridianSlicePoint_at_field (x : E 3) :
    meridianSlicePoint x 1 (x 2) = liftPhysical x := by
  simp [meridianSlicePoint_coords,liftPhysical]

/-- Rotation preserves the value of a lifted axisymmetric scalar for every
scale and height, including points on the symmetry axis. -/
theorem meridianSlicePoint_rotation {u : E 5 → ℝ} (hs : Axisymmetric5 u)
    (θ : ℝ) (x : E 3) (k z : ℝ) :
    u (meridianSlicePoint (Weak.rotate θ x) k z) = u (meridianSlicePoint x k z) := by
  apply hs
  · have hr : (Weak.rotate θ x 0)^2+(Weak.rotate θ x 1)^2 = (x 0)^2+(x 1)^2 := by
      simpa [Weak.horizontalMoment,pow_two] using (Weak.rotate_moments θ x x).1
    simp [rhoSquared5,meridianSlicePoint_coords,Fin.sum_univ_succ,mul_pow]
    linarith only [congrArg (fun r : ℝ => k^2*r) hr]
  · simp [meridianSlicePoint_coords]

set_option backward.isDefEq.respectTransparency false in
/-- The vertical derivative and the horizontal Euler derivative of the
poloidal scalar are invariant under physical rotation. -/
theorem lifted_poloidal_derivatives_rotate {u : E 5 → ℝ} (hs : Axisymmetric5 u)
    (hu : Differentiable ℝ u) (θ : ℝ) (x : E 3) :
    let y := Weak.rotate θ x
    spatialPartial 4 u (liftPhysical y) = spatialPartial 4 u (liftPhysical x) ∧
      y 0*spatialPartial 0 u (liftPhysical y)+y 1*spatialPartial 1 u (liftPhysical y) =
        x 0*spatialPartial 0 u (liftPhysical x)+x 1*spatialPartial 1 u (liftPhysical x) := by
  let e := fun i : Fin 5 => EuclideanSpace.single i (1:ℝ)
  let v := fun y : E 3 => y 0 • e 0+y 1 • e 1
  have hZ (y : E 3) : HasDerivAt (fun z => u (meridianSlicePoint y 1 z))
      (spatialPartial 4 u (liftPhysical y)) (y 2) := by
    have h : HasDerivAt (meridianSlicePoint y 1) (e 4) (y 2) := by
      change HasDerivAt (fun k : ℝ => (1:ℝ) • v y + k • e 4) (e 4) (y 2)
      simpa only [Pi.add_def,zero_add,one_smul] using ((hasDerivAt_const (y 2) ((1:ℝ) • v y)).add ((hasDerivAt_id' (y 2)).smul_const (e 4)))
    simpa only [Function.comp_def,meridianSlicePoint_at_field,spatialPartial,e] using
      (hu (meridianSlicePoint y 1 (y 2))).hasFDerivAt.comp_hasDerivAt (y 2) h
  have hR (y : E 3) : HasDerivAt (fun k => u (meridianSlicePoint y k (y 2)))
      (y 0*spatialPartial 0 u (liftPhysical y)+y 1*spatialPartial 1 u (liftPhysical y)) 1 := by
    have h : HasDerivAt (fun k => meridianSlicePoint y k (y 2)) (v y) 1 := by
      simpa [meridianSlicePoint,v,e] using (((hasDerivAt_id' (1:ℝ)).smul_const (v y)).add_const (y 2 • e 4))
    simpa only [Function.comp_def,meridianSlicePoint_at_field,v,map_add,map_smul,smul_eq_mul,spatialPartial,e] using
      (hu (meridianSlicePoint y 1 (y 2))).hasFDerivAt.comp_hasDerivAt 1 h
  have hz := hZ (Weak.rotate θ x)
  have hr := hR (Weak.rotate θ x)
  change HasDerivAt (fun z => u (meridianSlicePoint (Weak.rotate θ x) 1 z)) _ (x 2) at hz
  change HasDerivAt (fun k => u (meridianSlicePoint (Weak.rotate θ x) k (x 2))) _ 1 at hr
  simp only [meridianSlicePoint_rotation hs] at hz hr
  exact ⟨hz.unique (hZ x),hr.unique (hR x)⟩

/-- The classical reconstruction from two lifted axisymmetric scalars
produces an axisymmetric Cartesian magnetic field at every physical point. -/
theorem classical_field_rotates (d : PhysicalData) {t : ℝ} (hw : Axisymmetric5 (d.w t))
    (hq : Axisymmetric5 (d.q t)) (hd : Differentiable ℝ (d.w t)) (θ : ℝ) (x : E 3) :
    d.magneticField t (Weak.rotate θ x) = Weak.rotate θ (d.magneticField t x) := by
  obtain ⟨hz,hr⟩ := lifted_poloidal_derivatives_rotate hw hd θ x
  have hv {u : E 5 → ℝ} (hs : Axisymmetric5 u) :
      u (liftPhysical (Weak.rotate θ x)) = u (liftPhysical x) := by
    rw [←meridianSlicePoint_at_field,←meridianSlicePoint_at_field x]
    exact meridianSlicePoint_rotation hs θ x 1 (x 2)
  have hpol : PhysicalData.poloidalFrom (d.w t) (Weak.rotate θ x) =
      Weak.rotate θ (PhysicalData.poloidalFrom (d.w t) x) := by
    ext i
    fin_cases i
    · change -(Weak.rotate θ x 0)*_ = Real.cos θ*(-x 0*_) - Real.sin θ*(-x 1*_)
      rw [hz]; simp [Weak.rotate]; ring
    · change -(Weak.rotate θ x 1)*_ = Real.sin θ*(-x 0*_) + Real.cos θ*(-x 1*_)
      rw [hz]; simp [Weak.rotate]; ring
    · change 2*d.w t _+Weak.rotate θ x 0*_+Weak.rotate θ x 1*_ = 2*d.w t _+x 0*_+x 1*_
      rw [hv hw]
      linarith only [hr]
  have htor : PhysicalData.toroidalFrom (d.q t) (Weak.rotate θ x) =
      Weak.rotate θ (PhysicalData.toroidalFrom (d.q t) x) := by
    ext i
    fin_cases i
    · change -(Weak.rotate θ x 1)*d.q t _ = Real.cos θ*(-x 1*d.q t _)-Real.sin θ*(x 0*d.q t _)
      rw [hv hq]; simp [Weak.rotate]; ring
    · change Weak.rotate θ x 0*d.q t _ = Real.sin θ*(-x 1*d.q t _)+Real.cos θ*(x 0*d.q t _)
      rw [hv hq]; simp [Weak.rotate]; ring
    · rfl
  change _ = Weak.axialRotation θ (_ + _)
  rw [map_add]
  exact congrArg₂ (·+·) hpol htor

end Cowling
