module

public import Cowling.ClassicalParabolicContact

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling

/-- On the interval from zero to the comparison radius this concave
quadratic is increasing, and its slope is at most four times the radius. -/
def parabolicModulus (δ r : ℝ) : ℝ := 4*δ*r-r^2

theorem parabolic_modulus_lipschitz {δ r s : ℝ} (hr : r ∈ Icc 0 δ) (hs : s ∈ Icc 0 δ) :
    |parabolicModulus δ s-parabolicModulus δ r| ≤ (4*δ)*|s-r| := by
  rw [show parabolicModulus δ s-parabolicModulus δ r = (4*δ-(s+r))*(s-r) by unfold parabolicModulus; ring,
    abs_mul,abs_of_nonneg (by linarith only [hr.1,hr.2,hs.1,hs.2] : 0 ≤ 4*δ-(s+r))]
  exact mul_le_mul_of_nonneg_right (by linarith only [hr.1,hs.1]) (abs_nonneg _)

/-- At a two-point contact both gradients are controlled by the largest
slope of the comparison modulus. -/
theorem parabolic_contact_gradients {n : ℕ} {u : E n → ℝ} {x y : E n} {δ M : ℝ}
    (hM : 0 ≤ M) (hr : ‖x-y‖ < δ) (hx : DifferentiableAt ℝ u x) (hy : DifferentiableAt ℝ u y)
    (hm : IsLocalMax (fun z : E n × E n => u z.1-u z.2-M*parabolicModulus δ ‖z.1-z.2‖) (x,y)) :
    ‖gradient u x‖ ≤ M*(4*δ) ∧ ‖gradient u y‖ ≤ M*(4*δ) := by
  have hδ := (norm_nonneg (x-y)).trans hr.le
  have one {f : E n → ℝ} {a b : E n} (hf : DifferentiableAt ℝ f a) (hab : ‖a-b‖ < δ)
      (H : ∀ᶠ z in 𝓝 a, f z-f a ≤ M*(parabolicModulus δ ‖z-b‖-parabolicModulus δ ‖a-b‖)) :
      ‖gradient f a‖ ≤ M*(4*δ) := by
    apply gradient_of_upper_increments (by positivity) hf
    have near : ∀ᶠ z in 𝓝 a, ‖z-b‖ < δ := (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const hab
    filter_upwards [H,near] with z hz hn
    have h := parabolic_modulus_lipschitz ⟨norm_nonneg _,hab.le⟩ ⟨norm_nonneg _,hn.le⟩
    have l : |‖z-b‖-‖a-b‖| ≤ ‖z-a‖ := by simpa only [←dist_eq_norm] using abs_dist_sub_le z a b
    exact hz.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left l (by positivity)))) hM).trans_eq (mul_assoc ..).symm)
  constructor
  · apply one hx hr
    have hc : ContinuousAt (fun z : E n => (z,y)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually hm] with z h
    change u z-u y-M*parabolicModulus δ ‖z-y‖ ≤ u x-u y-M*parabolicModulus δ ‖x-y‖ at h
    linarith only [h]
  · have H : ‖gradient (fun z => -u z) y‖ ≤ M*(4*δ) := by
      apply one hy.neg (by simpa only [norm_sub_rev y x] using hr : ‖y-x‖ < δ)
      have hc : ContinuousAt (fun z : E n => (x,z)) y := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually hm] with z h
      change u x-u z-M*parabolicModulus δ ‖x-z‖ ≤ u x-u y-M*parabolicModulus δ ‖x-y‖ at h
      rw [norm_sub_rev z x,norm_sub_rev y x]
      simp only [Pi.neg_apply]
      linarith only [h]
    rwa [←(InnerProductSpace.toDual ℝ (E n)).norm_map (gradient (fun z => -u z) y),cartesian_gradient_dual,
      fderiv_fun_neg,norm_neg,←cartesian_gradient_dual,LinearIsometryEquiv.norm_map] at H

/-- A contact between two points also controls the values along any two
affine lines through those points. -/
theorem parabolic_contact_lines {n : ℕ} {u : E n → ℝ} {x y : E n} {δ M : ℝ}
    (hm : IsLocalMax (fun z : E n × E n => u z.1-u z.2-M*parabolicModulus δ ‖z.1-z.2‖) (x,y))
    (v w : E n) : ∀ᶠ t : ℝ in 𝓝 0, u (x+t • v)-u (y+t • w) ≤
      u x-u y+M*(parabolicModulus δ ‖(x+t • v)-(y+t • w)‖-parabolicModulus δ ‖x-y‖) := by
  let p (t : ℝ) := (x+t • v,y+t • w)
  have c : Continuous p := (continuous_const.add (continuous_id.smul continuous_const)).prodMk
    (continuous_const.add (continuous_id.smul continuous_const))
  have e : p 0 = (x,y) := by simp [p]
  filter_upwards [c.continuousAt.eventually (e.symm ▸ hm)] with t ht
  dsimp only [p] at ht
  simp only [zero_smul,add_zero] at ht
  linarith only [ht]

/-- Reflection of the longitudinal displacements supplies a strictly
negative second-derivative term even for different diffusivities. -/
theorem parabolic_longitudinal_contact {n : ℕ} {u : E n → ℝ} {x y e : E n} {δ M r : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (hr : 0 < r)
    (he : ‖e‖ = 1) (hxy : x-y = r • e)
    (hm : IsLocalMax (fun z : E n × E n => u z.1-u z.2-M*parabolicModulus δ ‖z.1-z.2‖) (x,y)) (a b : ℝ) :
    a^2*fderiv ℝ (fderiv ℝ u) x e e-b^2*fderiv ℝ (fderiv ℝ u) y e e ≤ -2*M*(a+b)^2 := by
  have h := parabolic_contact_lines hm (a • e) ((-b) • e)
  have near : ∀ᶠ t : ℝ in 𝓝 0, 0 < r+(a+b)*t :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds (by simpa using hr)
  have e₀ : ‖x-y‖ = r := by rw [hxy,norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one]
  have H := quadratic_line_contact hx hy (a • e) ((-b) • e) (A := M*(4*δ-2*r)*(a+b)) (B := -M*(a+b)^2) (by
    filter_upwards [h,near] with t ht pos
    have shift : (x+t • (a • e))-(y+t • ((-b) • e)) = (r+(a+b)*t) • e := by
      rw [show ∀ v w : E n, (x+v)-(y+w) = (x-y)+(v-w) from fun _ _ => by abel,hxy,smul_smul,smul_smul,←sub_smul,←add_smul]
      congr 1; ring
    rw [e₀,shift,norm_smul,Real.norm_eq_abs,abs_of_pos pos,he,mul_one] at ht
    exact ht.trans_eq (by unfold parabolicModulus; ring))
  simp only [map_smul,smul_apply,smul_eq_mul] at H
  linarith only [H]

/-- Synchronous transverse displacements create a second-derivative error
proportional to the square of the difference of their speeds. -/
theorem parabolic_transverse_contact {n : ℕ} {u : E n → ℝ} {x y e : E n} {δ M : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (hM : 0 ≤ M) (hr : 0 < ‖x-y‖) (hδ : ‖x-y‖ < δ)
    (he : ‖e‖ = 1) (hort : inner ℝ (x-y) e = 0)
    (hm : IsLocalMax (fun z : E n × E n => u z.1-u z.2-M*parabolicModulus δ ‖z.1-z.2‖) (x,y)) (a b : ℝ) :
    a^2*fderiv ℝ (fderiv ℝ u) x e e-b^2*fderiv ℝ (fderiv ℝ u) y e e ≤
      M*(4*δ)*(a-b)^2/‖x-y‖ := by
  let r := ‖x-y‖
  let Z (t : ℝ) := (x-y)+(t*(a-b)) • e
  have shift (t : ℝ) : (x+t • (a • e))-(y+t • (b • e)) = Z t := by
    dsimp only [Z]
    rw [show ∀ v w : E n, (x+v)-(y+w) = (x-y)+(v-w) from fun _ _ => by abel,smul_smul,smul_smul,←sub_smul,mul_sub]
  have square (t : ℝ) : ‖Z t‖^2 = r^2+(a-b)^2*t^2 := by
    dsimp only [Z]
    rw [norm_add_sq_real,real_inner_smul_right,hort,mul_zero,mul_zero,add_zero,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    dsimp only [r]; ring
  let β := M*(4*δ)*(a-b)^2/(2*r)
  have h := parabolic_contact_lines hm (a • e) (b • e)
  have H := quadratic_line_contact hx hy (a • e) (b • e) (A := 0) (B := β) (by
    filter_upwards [h] with t ht
    rw [shift] at ht
    have grow : r ≤ ‖Z t‖ := (sq_le_sq₀ hr.le (norm_nonneg _)).mp (by rw [square]; exact le_add_of_nonneg_right (by positivity))
    have hlen : ‖Z t‖-r ≤ ((a-b)^2*t^2)/(2*r) := (le_div_iff₀ (mul_pos (by norm_num) hr)).mpr (by
      nlinarith only [square t,sq_nonneg (‖Z t‖-r)])
    have mod : parabolicModulus δ ‖Z t‖-parabolicModulus δ r ≤ 4*δ*((a-b)^2*t^2/(2*r)) := by
      have sq := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr grow
      unfold parabolicModulus
      linarith only [mul_le_mul_of_nonneg_left hlen (by linarith only [hr,hδ] : 0 ≤ 4*δ),sq]
    calc _ ≤ u x-u y+M*(parabolicModulus δ ‖Z t‖-parabolicModulus δ r) := ht
         _ ≤ u x-u y+M*(4*δ*((a-b)^2*t^2/(2*r))) := add_le_add le_rfl (mul_le_mul_of_nonneg_left mod hM)
         _ = _ := by dsimp only [β]; ring)
  simp only [map_smul,smul_apply,smul_eq_mul] at H
  have eq : 2*β = M*(4*δ)*(a-b)^2/r := by dsimp only [β]; ring
  linarith only [H,eq]

end Cowling
