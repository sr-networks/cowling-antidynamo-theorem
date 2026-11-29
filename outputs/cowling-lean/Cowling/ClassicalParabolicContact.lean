module

public import Cowling.ClassicalParabolicComparison
public import Cowling.ClassicalCavityOscillation

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling

/-- The second derivative of the restriction of a twice differentiable
spatial function to an affine line is its Hessian on the line direction. -/
theorem spatial_affine_line_jet {n : ℕ} {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (v : E n) :
    let p := fun t : ℝ => x+t • v
    HasDerivAt (f ∘ p) (fderiv ℝ f x v) 0 ∧
      HasDerivAt (deriv (f ∘ p)) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  intro p
  have h (t : ℝ) : HasDerivAt p v t := by
    simpa only [p,Pi.add_def,zero_add,one_smul] using (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const v)
  have h₀ : p 0 = x := by simp [p]
  have H : ContDiffAt ℝ 2 f (p 0) := h₀.symm ▸ hf
  refine ⟨by simpa only [h₀] using H.differentiableAt (by decide) |>.hasFDerivAt.comp_hasDerivAt 0 (h 0),?_⟩
  let g := fun z => fderiv ℝ f z v
  have he : deriv (f ∘ p) =ᶠ[𝓝 0] g ∘ p :=
    ((h 0).continuousAt.eventually (H.eventually (by decide))).mono
      (fun t ht => ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (h t)).deriv)
  have hd := (H.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hg : HasFDerivAt g ((fderiv ℝ (fderiv ℝ f) (p 0)).flip v) (p 0) := by
    have hgr : DifferentiableAt ℝ g (p 0) := hd.clm_apply (differentiableAt_const v)
    convert hgr.hasFDerivAt using 1
    dsimp only [g]
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  exact (by simpa only [h₀,ContinuousLinearMap.flip_apply] using hg.comp_hasDerivAt 0 (h 0) :
    HasDerivAt (g ∘ p) (fderiv ℝ (fderiv ℝ f) x v v) 0).congr_of_eventuallyEq he

/-- The second derivative at a local maximum of a continuous real function
is nonpositive whenever the derivative of its derivative exists there. -/
theorem second_at_local_maximum {F : ℝ → ℝ} {H : ℝ} (cont : ContinuousAt F 0) (hm : IsLocalMax F 0)
    (h : HasDerivAt (deriv F) H 0) : H ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos (h.deriv.symm ▸ hp) hm.deriv_eq_zero cont
  have he : F =ᶠ[𝓝 0] fun _ => F 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, F t ≤ F 0 from hm,show ∀ᶠ t in 𝓝 0, F 0 ≤ F t from hmin]
      with t ht hs using le_antisymm ht hs
  exact hp.ne' (h.deriv.symm.trans (by simpa using he.deriv.deriv_eq))

/-- A quadratic touching the difference of two spatial slices along
affine lines bounds the difference of their directional second derivatives. -/
theorem quadratic_line_contact {n : ℕ} {u : E n → ℝ} {x y : E n}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (v w : E n) {A B : ℝ}
    (bound : ∀ᶠ t : ℝ in 𝓝 0, u (x+t • v)-u (y+t • w) ≤ u x-u y+A*t+B*t^2) :
    fderiv ℝ (fderiv ℝ u) x v v-fderiv ℝ (fderiv ℝ u) y w w ≤ 2*B := by
  let p (t : ℝ) := x+t • v
  let q (t : ℝ) := y+t • w
  let F (t : ℝ) := u (p t)-u (q t)-(A*t+B*t^2)
  have p0 : p 0 = x := by simp [p]
  have q0 : q 0 = y := by simp [q]
  have px := spatial_affine_line_jet hx v
  have py := spatial_affine_line_jet hy w
  have pp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have pq : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have ht (t : ℝ) : HasDerivAt (fun s => A*s+B*s^2) (A+B*(2*t)) t := by
    simpa [Pi.add_def] using ((hasDerivAt_id' t).const_mul A).add (((hasDerivAt_id' t).pow 2).const_mul B)
  have hm : IsLocalMax F 0 := by
    filter_upwards [bound] with t ht
    simpa only [F,p0,q0,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] using (show F t ≤ u x-u y by dsimp only [F,p,q]; linarith only [ht])
  have eq : deriv F =ᶠ[𝓝 0] fun t => deriv (u ∘ p) t-deriv (u ∘ q) t-(A+B*(2*t)) := by
    have dx := pp.continuousAt.eventually ((show ContDiffAt ℝ 2 u (p 0) from p0.symm ▸ hx).eventually (by decide))
    have dy := pq.continuousAt.eventually ((show ContDiffAt ℝ 2 u (q 0) from q0.symm ▸ hy).eventually (by decide))
    filter_upwards [dx,dy] with t ht₁ ht₂
    have dp : DifferentiableAt ℝ p t := by simpa only [p,Pi.add_def] using (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const v) |>.differentiableAt
    have dq : DifferentiableAt ℝ q t := by simpa only [q,Pi.add_def] using (hasDerivAt_const t y).add ((hasDerivAt_id' t).smul_const w) |>.differentiableAt
    exact (((ht₁.differentiableAt (by decide)).comp t dp).hasDerivAt.sub
      ((ht₂.differentiableAt (by decide)).comp t dq).hasDerivAt |>.sub (ht t)).deriv
  have hs := ((px.2.sub py.2).sub ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul B).const_add A)).congr_of_eventuallyEq eq
  have hc : ContinuousAt F 0 := (px.1.continuousAt.sub py.1.continuousAt).sub (ht 0).continuousAt
  have h := second_at_local_maximum hc hm hs
  linarith only [h]

/-- A local upper bound on spatial increments gives the same bound on the
gradient norm at the contact point. -/
theorem gradient_of_upper_increments {n : ℕ} {u : E n → ℝ} {x : E n} {M : ℝ} (hM : 0 ≤ M)
    (hu : DifferentiableAt ℝ u x) (he : ∀ᶠ z in 𝓝 x, u z-u x ≤ M*‖z-x‖) :
    ‖gradient u x‖ ≤ M := by
  let v := gradient u x
  let p (t : ℝ) := x+t • v
  have hp : HasDerivAt p v 0 := by
    simpa only [p,Pi.add_def,zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have h0 : p 0 = x := by simp [p]
  have hd := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have bound : fderiv ℝ u x v ≤ M*‖v‖ := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    have H := (hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually (h0.symm ▸ he)
    filter_upwards [self_mem_nhdsWithin,H] with t ht hh
    have pos : 0 < t := ht
    rw [slope_def_field,Function.comp_apply,Function.comp_apply,h0,sub_zero,div_le_iff₀ pos]
    simpa only [p,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_left_comm,mul_comm,mul_assoc] using hh
  rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,show gradient u x = v from rfl,
    real_inner_self_eq_norm_sq] at bound
  by_cases hv : 0 < ‖v‖
  · exact le_of_mul_le_mul_right (by simpa only [sq] using bound) hv
  · exact (le_of_not_gt hv).trans hM

end Cowling
