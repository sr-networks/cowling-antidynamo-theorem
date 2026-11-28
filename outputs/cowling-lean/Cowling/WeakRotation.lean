module

public import Cowling.WeakMeridionalProjection

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Cowling.Weak

theorem rotate_norm (θ : ℝ) (x : E 3) : ‖rotate θ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3_sq,norm3_sq]
  simp only [rotate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,WithLp.ofLp_toLp]
  change (Real.cos θ*x 0-Real.sin θ*x 1)^2+(Real.sin θ*x 0+Real.cos θ*x 1)^2+(x 2)^2 = _
  nlinarith only [congrArg (fun a => a*((x 0)^2+(x 1)^2)) (Real.sin_sq_add_cos_sq θ)]

/-- A physical rotation is a volume-preserving linear isometry on all of space. -/
def axialRotation (θ : ℝ) : E 3 ≃ₗᵢ[ℝ] E 3 where
  toFun := rotate θ
  invFun := rotate (-θ)
  left_inv := rotate_inverse θ
  right_inv := by intro x; simpa using rotate_inverse (-θ) x
  map_add' x y := by ext i; fin_cases i <;> simp [rotate] <;> ring
  map_smul' k x := by ext i; fin_cases i <;> simp [rotate] <;> ring
  norm_map' := rotate_norm θ

theorem axialRotation_preserves_volume (θ : ℝ) : MeasurePreserving (rotate θ) volume volume :=
  (axialRotation θ).measurePreserving

theorem rotate_moments (θ : ℝ) (x b : E 3) :
    horizontalMoment (rotate θ x) (rotate θ b) = horizontalMoment x b ∧
    toroidalAmplitude (rotate θ x) (rotate θ b) = toroidalAmplitude x b := by
  simp [horizontalMoment,toroidalAmplitude,rotate]
  constructor
  · nlinarith only [congrArg (fun a => a*(x 0*b 0+x 1*b 1)) (Real.sin_sq_add_cos_sq θ)]
  · nlinarith only [congrArg (fun a => a*(x 0*b 1-x 1*b 0)) (Real.sin_sq_add_cos_sq θ)]

theorem meridionalPart_rotate (θ : ℝ) (x b : E 3) :
    rotate θ (b-azimuthalPart x b) = rotate θ b-azimuthalPart (rotate θ x) (rotate θ b) := by
  change axialRotation θ (b-azimuthalPart x b) = _
  rw [map_sub,azimuthalPart,azimuthalPart,map_smul,(rotate_moments θ x b).2]
  congr 2
  have hr : rhoSquared3 (rotate θ x) = rhoSquared3 x := by
    simpa [rhoSquared3,horizontalMoment,pow_two] using (rotate_moments θ x x).1
  change rotate θ (unitCavityField x) = unitCavityField (rotate θ x)
  unfold unitCavityField
  rw [hr]
  ext i
  fin_cases i <;> simp [rotate] <;> ring

/-- In the rotated frame of a smooth equivariant field, the first and third
components on the meridian determine the whole physical meridional projection. -/
theorem equivariant_meridian_components {f : E 3 → E 3} (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x))
    (x : E 3) (hr : 0 < (radiusHeight x).1) :
    let r := (radiusHeight x).1
    let y := meridianSection (rhoSquared3 x,x 2)
    f x-azimuthalPart x (f x) = !₂[x 0/r*f y 0,x 1/r*f y 0,f y 2] := by
  let r := (radiusHeight x).1
  let y := meridianSection (rhoSquared3 x,x 2)
  have hy : y = !₂[r,0,x 2] := rfl
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  change y = rotate θ x at hθ
  have hrec : x = rotate (-θ) y := by rw [hθ,rotate_inverse]
  have hpart : f y-azimuthalPart y (f y) = !₂[f y 0,0,f y 2] := by
    have hρ : rhoSquared3 y = r^2 := by rw [rhoSquared3,hy]; simp
    ext i
    fin_cases i <;> simp [azimuthalPart,toroidalAmplitude,unitCavityField,hρ,show y 0 = r from rfl,
      show y 1 = 0 from rfl]
    field_simp [show r ≠ 0 from hr.ne']
    ring
  have h0 : x 0 = Real.cos (-θ)*r := by
    conv_lhs => rw [hrec,hy]
    simp [rotate]
  have h1 : x 1 = Real.sin (-θ)*r := by
    conv_lhs => rw [hrec,hy]
    simp [rotate]
  change f x-azimuthalPart x (f x) = !₂[x 0/r*f y 0,x 1/r*f y 0,f y 2]
  calc
    _ = rotate (-θ) (f y-azimuthalPart y (f y)) := by rw [meridionalPart_rotate,←hrot,←hrec]
    _ = _ := by
      rw [hpart]
      ext i
      fin_cases i <;> simp [rotate,h0,h1,show r ≠ 0 from hr.ne']
      field_simp [show r ≠ 0 from hr.ne']

end Cowling.Weak
