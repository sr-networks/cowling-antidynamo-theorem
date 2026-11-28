module

public import Cowling.WeakBarrier
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! A single meridional supersolution can be used on the conductor and on every
vacuum component. A decaying profile bounds it at infinity. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The meridional operator acts on the azimuthal component of the vector potential.
The radial coordinate is positive and the second argument is the axial coordinate. -/
def meridionalOp (η a v : ℝ) (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  radialPotentialOp η a (fun q => f q z) r + η * deriv (deriv (f r)) z - v * deriv (f r) z

/-- This positive homogeneous concave function combines two positive supersolutions. -/
def parallelSum (x y : ℝ) : ℝ := x*y/(x+y)

theorem parallelSum_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < parallelSum x y ∧ parallelSum x y ≤ x ∧ parallelSum x y ≤ y := by
  unfold parallelSum
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg x]),
    (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg y])⟩

/-- These are the first and second derivatives of the parallel sum along a curve.
The last square is the entire second-order correction from composing with the two profiles. -/
theorem deriv_parallelSum {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (h : f x + g x ≠ 0) :
    let S := f x + g x
    let u := fun t => parallelSum (f t) (g t)
    deriv u x = ((g x)^2 * deriv f x + (f x)^2 * deriv g x) / S^2 ∧
    deriv (deriv u) x = ((g x)^2 * deriv (deriv f) x + (f x)^2 * deriv (deriv g) x) / S^2 -
      2 * (g x * deriv f x - f x * deriv g x)^2 / S^3 := by
  have hd {t : ℝ} (hf' : DifferentiableAt ℝ f t) (hg' : DifferentiableAt ℝ g t) (hn : f t + g t ≠ 0) :
      deriv (fun q => parallelSum (f q) (g q)) t =
        ((g t)^2*deriv f t + (f t)^2*deriv g t)/(f t+g t)^2 := by
    have he := ((hf'.hasDerivAt.fun_mul hg'.hasDerivAt).fun_div
      (hf'.hasDerivAt.fun_add hg'.hasDerivAt) hn).deriv
    change deriv (fun q => f q * g q / (f q + g q)) t = _
    rw [he]
    ring
  have df := hf.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  refine ⟨hd df dg h, ?_⟩
  have hnear : deriv (fun q => parallelSum (f q) (g q)) =ᶠ[𝓝 x]
      fun t => ((g t)^2*deriv f t + (f t)^2*deriv g t)/(f t+g t)^2 := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp),
      (hf.continuousAt.add hg.continuousAt).eventually_ne h] with t ha hb hn
    exact hd (ha.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num)) hn
  have ddf := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have ddg := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hn := (((dg.hasDerivAt.fun_pow 2).fun_mul ddf).fun_add ((df.hasDerivAt.fun_pow 2).fun_mul ddg))
  have hs := (df.hasDerivAt.fun_add dg.hasDerivAt).fun_pow 2
  have he := (hn.fun_div hs (pow_ne_zero _ h)).congr_of_eventuallyEq hnear
  rw [he.deriv]
  field_simp [h]
  ring

/-- The diffusion of the parallel sum is bounded above by the weighted diffusions
of its factors. First-order and zeroth-order terms are accounted for exactly. -/
theorem meridionalOp_parallelSum {f g : ℝ → ℝ → ℝ} {r z η a v : ℝ} (hr : 0 < r)
    (hf : 0 < f r z) (hg : 0 < g r z) (hη : 0 ≤ η)
    (hfr : ContDiffAt ℝ 2 (fun q => f q z) r) (hfz : ContDiffAt ℝ 2 (f r) z)
    (hgr : ContDiffAt ℝ 2 (fun q => g q z) r) (hgz : ContDiffAt ℝ 2 (g r) z) :
    meridionalOp η a v (fun q s => parallelSum (f q s) (g q s)) r z ≤
      ((g r z)^2 * meridionalOp η a v f r z + (f r z)^2 * meridionalOp η a v g r z) /
        (f r z + g r z)^2 := by
  have hs : 0 < f r z + g r z := add_pos hf hg
  obtain ⟨dr, drr⟩ := deriv_parallelSum hfr hgr hs.ne'
  obtain ⟨dz, dzz⟩ := deriv_parallelSum hfz hgz hs.ne'
  simp only [meridionalOp, radialPotentialOp, dr, drr, dz, dzz]
  unfold parallelSum
  field_simp [hr, hs]
  nlinarith only [mul_nonneg (mul_nonneg hη (sq_nonneg r))
    (sq_nonneg (g r z * deriv (fun q => f q z) r - f r z * deriv (fun q => g q z) r)),
    mul_nonneg (mul_nonneg hη (sq_nonneg r))
    (sq_nonneg (g r z * deriv (f r) z - f r z * deriv (g r) z))]

/-- The square root in the numerator has the same axial behavior as the local barrier.
The denominator makes the energy finite in the full meridional half-plane. -/
def exteriorProfile (c r z : ℝ) : ℝ := c * Real.sqrt r / (1+r^2+z^2)

/-- These are the meridional logarithmic derivatives of the exterior profile. -/
theorem exteriorProfile_first (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    let S := 1+r^2+z^2
    HasDerivAt (fun q => exteriorProfile c q z)
      (exteriorProfile c r z * (1/(2*r)-2*r/S)) r ∧
    HasDerivAt (exteriorProfile c r) (exteriorProfile c r z * (-(2*z)/S)) z := by
  have hs : 0 < 1+r^2+z^2 := by positivity
  have hroot : 1/(2*Real.sqrt r) = Real.sqrt r/(2*r) := by
    field_simp [Real.sqrt_ne_zero'.mpr hr]
    nlinarith only [Real.sq_sqrt hr.le]
  have h₁ := (((hasDerivAt_pow 2 r).const_add 1).add_const (z^2))
  have h₂ := (hasDerivAt_pow 2 z).const_add (1+r^2)
  constructor
  · convert! (((Real.hasDerivAt_sqrt hr.ne').const_mul c).fun_div h₁ hs.ne') using 1
    unfold exteriorProfile
    rw [hroot]
    field_simp
    ring
  · convert! ((hasDerivAt_const z (c*Real.sqrt r)).fun_div h₂ hs.ne') using 1
    unfold exteriorProfile
    field_simp
    ring

/-- The vacuum operator is strictly negative on the positive exterior profile.
The formula also displays the entire drift for radially compressible flow. -/
theorem meridionalOp_exteriorProfile (c η a v : ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    let S := 1+r^2+z^2
    meridionalOp η a v (exteriorProfile c) r z = exteriorProfile c r z *
      (η*(-3/(4*r^2)-8/S^2)-a*(3/2-2*r^2/S)+v*(2*z/S)) := by
  let Q := exteriorProfile c
  let S := 1+r^2+z^2
  have hs : S ≠ 0 := by dsimp [S]; positivity
  obtain ⟨qr, qz⟩ := exteriorProfile_first c hr z
  have dr : deriv (fun q => Q q z) =ᶠ[𝓝 r] fun q => Q q z * (1/(2*q)-2*q/(1+q^2+z^2)) := by
    filter_upwards [Ioi_mem_nhds hr] with q hq using (exteriorProfile_first c hq z).1.deriv
  have dz : deriv (Q r) = fun s => Q r s * (-(2*s)/(1+r^2+s^2)) :=
    funext (fun s => (exteriorProfile_first c hr s).2.deriv)
  have sr := (((hasDerivAt_pow 2 r).const_add 1).add_const (z^2))
  have sz := (hasDerivAt_pow 2 z).const_add (1+r^2)
  have lr := ((hasDerivAt_const r (1 : ℝ)).fun_div ((hasDerivAt_id' r).const_mul 2)
    (by positivity : 2*r ≠ 0)).fun_sub (((hasDerivAt_id' r).const_mul 2).fun_div sr hs)
  have lz := (((hasDerivAt_id' z).const_mul 2).neg).fun_div sz hs
  have qrr := (qr.fun_mul lr).congr_of_eventuallyEq dr
  have qzz := (qz.fun_mul lz).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq dz)
  change radialPotentialOp η a (fun q => Q q z) r + η*deriv (deriv (Q r)) z -
    v*deriv (Q r) z = _
  rw [radialPotentialOp, qrr.deriv, qzz.deriv, qr.deriv, qz.deriv]
  change _ = Q r z * (η*(-3/(4*r^2)-8/(1+r^2+z^2)^2)-a*(3/2-2*r^2/(1+r^2+z^2))+v*(2*z/(1+r^2+z^2)))
  dsimp only [Q, Pi.neg_apply]
  field_simp [show 1+r^2+z^2 ≠ 0 from hs]
  ring

/-- After discarding favorable diffusion, the possible growth of the exterior profile
in the conductor is bounded by the velocity coefficients uniformly in space. -/
theorem exteriorProfile_growth {c η a v L r : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (ha : |a| ≤ L) (hv : |v| ≤ L) (hr : 0 < r) (z : ℝ) :
    meridionalOp η a v (exteriorProfile c) r z ≤ (3*L)*exteriorProfile c r z := by
  let S := 1+r^2+z^2
  have hs : 0 < S := by dsimp [S]; positivity
  have hfrac : 0 ≤ 2*r^2/S := by positivity
  have hle : 2*r^2/S ≤ 2 := (div_le_iff₀ hs).2 (by dsimp [S]; nlinarith only [sq_nonneg z])
  have hx : |3/2-2*r^2/S| ≤ (2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |2*z/S| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs, abs_le]
    dsimp [S]
    constructor <;> nlinarith [sq_nonneg (z+1), sq_nonneg (z-1), sq_nonneg r]
  have hdiff : η*(-3/(4*r^2)-8/S^2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη (by
    have h₁ : 0 ≤ 3/(4*r^2) := by positivity
    have h₂ : 0 ≤ 8/S^2 := by positivity
    rw [neg_div]
    linarith)
  have ha' := mul_le_mul ha hx (abs_nonneg _) (le_trans (abs_nonneg a) ha)
  have hv' := mul_le_mul hv hz (abs_nonneg _) (le_trans (abs_nonneg v) hv)
  rw [← abs_mul] at ha' hv'
  have hQ : 0 ≤ exteriorProfile c r z := by unfold exteriorProfile; positivity
  rw [meridionalOp_exteriorProfile _ _ _ _ hr z, mul_comm (3*L)]
  apply mul_le_mul_of_nonneg_left _ hQ
  change η*(-3/(4*r^2)-8/S^2)-a*(3/2-2*r^2/S)+v*(2*z/S) ≤ 3*L
  linarith only [hdiff, neg_abs_le (a*(3/2-2*r^2/S)), le_abs_self (v*(2*z/S)), ha', hv']

/-- This global profile depends on neither the material interfaces nor the topology
of the vacuum. Its two factors interpolate between the axial and far-field estimates. -/
def transmissionBarrier (k c r z : ℝ) := parallelSum (weakPoloidalBarrier k r) (exteriorProfile c r z)

theorem weakPoloidalBarrier_smooth {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ContDiffAt ℝ 2 (weakPoloidalBarrier k) r := by
  have hb : ContDiff ℝ 2 (baseBarrier k) := by
    change ContDiff ℝ 2 (fun q : ℝ => 1-Real.exp (-k*q^2))
    fun_prop
  exact (hb.contDiffAt.rpow_const_of_ne (baseBarrier_pos hk hr).ne').div contDiffAt_id hr.ne'

/-- Both derivatives of the global profile extend through every conductor boundary
point off the axis, since a single formula is smooth on the entire open half-plane. -/
theorem transmissionBarrier_smooth {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ContDiffOn ℝ 2 (fun x : ℝ × ℝ => transmissionBarrier k c x.1 x.2) {x | 0 < x.1} := by
  intro x hx
  have hr : 0 < x.1 := hx
  have hd : 1+x.1^2+x.2^2 ≠ 0 := by positivity
  have hp := (weakPoloidalBarrier_smooth hk hr).comp x contDiffAt_fst
  have hq : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => exteriorProfile c q.1 q.2) x := by
    unfold exteriorProfile
    fun_prop (disch := first | exact hr.ne' | exact hd)
  have hP : 0 < weakPoloidalBarrier k x.1 := div_pos (Real.rpow_pos_of_pos (baseBarrier_pos hk hr) _) hr
  have hQ : 0 < exteriorProfile c x.1 x.2 := by unfold exteriorProfile; positivity
  exact ((hp.mul hq).div (hp.add hq) (add_pos hP hQ).ne').contDiffWithinAt

/-- A sufficiently large second profile preserves half of the damping of the first
profile even if the second one has a bounded positive drift term. -/
theorem parallelSum_damping {P Q m n rate C : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hr : 0 < rate) (h₁ : m ≤ -rate*P) (h₂ : n ≤ C*Q)
    (hdom : (1+2*C/rate)*P ≤ Q) :
    (Q^2*m+P^2*n)/(P+Q)^2 ≤ -(rate/2)*parallelSum P Q := by
  have hd : rate*P+2*C*P ≤ rate*Q := by
    have h := mul_le_mul_of_nonneg_left hdom hr.le
    field_simp at h
    nlinarith only [h]
  have h := mul_le_mul_of_nonneg_left hd (mul_pos hP hQ).le
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg Q))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg P))
  unfold parallelSum
  field_simp [add_pos hP hQ]
  nlinarith only [h, hsum]

/-- A bounded conductor has a single positive supersolution with a uniform decay
rate inside and nonpositive vacuum operator everywhere. Its size in the conductor
dominates half the original comparison profile. -/
theorem exists_global_transmission_barrier {η₀ L R : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ k c rate : ℝ, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      (∀ r > 0, ∀ z, 0 < transmissionBarrier k c r z ∧
        transmissionBarrier k c r z ≤ exteriorProfile c r z ∧
        meridionalOp 1 0 0 (transmissionBarrier k c) r z ≤ 0) ∧
      ∀ r > 0, ∀ z, r^2+z^2 ≤ R^2 → ∀ (η a v : ℝ), η₀ ≤ η → |a| ≤ L → |v| ≤ L →
        weakPoloidalBarrier k r / 2 ≤ transmissionBarrier k c r z ∧
        meridionalOp η a v (transmissionBarrier k c) r z ≤ -rate*transmissionBarrier k c r z := by
  obtain ⟨k, d, hk, hd, hvac, hbulk⟩ := uniform_poloidal_barrier hη hL R
  let b := 1+2*(3*L)/d
  let c := b * k^(3/4 : ℝ) * (1+R^2)
  have hb : 1 ≤ b := by dsimp [b]; have := div_nonneg (show 0 ≤ 2*(3*L) by positivity) hd.le; linarith
  have hc : 0 < c := by dsimp [c]; have := zero_lt_one.trans_le hb; positivity
  have hQ (r) (hr : 0 < r) (z : ℝ) : 0 < exteriorProfile c r z := by unfold exteriorProfile; positivity
  have hcombine (r) (hr : 0 < r) (z η a v : ℝ) (he : 0 ≤ η) :
      meridionalOp η a v (transmissionBarrier k c) r z ≤
        ((exteriorProfile c r z)^2 * radialPotentialOp η a (weakPoloidalBarrier k) r +
          (weakPoloidalBarrier k r)^2 * meridionalOp η a v (exteriorProfile c) r z) /
          (weakPoloidalBarrier k r+exteriorProfile c r z)^2 := by
    have hn : 1+r^2+z^2 ≠ 0 := by positivity
    have hgr : ContDiffAt ℝ 2 (fun y => exteriorProfile c y z) r := by
      unfold exteriorProfile; fun_prop (disch := first | exact hr.ne' | exact hn)
    have hgz : ContDiffAt ℝ 2 (exteriorProfile c r) z := by
      change ContDiffAt ℝ 2 (fun y => c*Real.sqrt r/(1+r^2+y^2)) z
      fun_prop (disch := exact hn)
    have h := meridionalOp_parallelSum (f := fun y _ => weakPoloidalBarrier k y)
      (g := exteriorProfile c) hr (hvac r hr).1 (hQ r hr z) he
      (weakPoloidalBarrier_smooth hk hr) contDiffAt_const hgr hgz (a := a) (v := v)
    change meridionalOp η a v (fun y s => parallelSum (weakPoloidalBarrier k y) (exteriorProfile c y s)) r z ≤ _
    simpa only [meridionalOp, deriv_const', deriv_const, Pi.zero_apply, mul_zero, add_zero, sub_zero] using h
  refine ⟨k,c,d/2,hk,hc,half_pos hd,?_,?_⟩
  · intro r hr z
    have hP := (hvac r hr).1
    have ⟨hp,_,hl⟩ := parallelSum_bounds hP (hQ r hr z)
    refine ⟨hp,hl,(hcombine r hr z 1 0 0 zero_le_one).trans ?_⟩
    have he : meridionalOp 1 0 0 (exteriorProfile c) r z ≤ 0 := by
      simpa using exteriorProfile_growth (L := 0) hc zero_le_one (a := 0) (v := 0) (by simp) (by simp) hr z
    exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hvac r hr).2)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he)) (sq_nonneg _)
  · intro r hr z hbox η a v he ha hv
    have hrR : r ≤ R := by nlinarith only [hr,hR,hbox,sq_nonneg z]
    have hP := (hvac r hr).1
    have hq := hQ r hr z
    have hu := (weakPoloidalBarrier_sqrt_bounds hk hr hrR).2
    have hdom : b*weakPoloidalBarrier k r ≤ exteriorProfile c r z := by
      apply (le_div_iff₀ (by positivity : 0 < 1+r^2+z^2)).2
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hb))
        (show 1+r^2+z^2 ≤ 1+R^2 by linarith) (by positivity)
        (show 0 ≤ b*(k^(3/4 : ℝ)*Real.sqrt r) by have := zero_le_one.trans hb; positivity)
      dsimp [c]; linarith only [h]
    constructor
    · have hPQ : weakPoloidalBarrier k r ≤ exteriorProfile c r z :=
        (le_mul_of_one_le_left hP.le hb).trans hdom
      change _ ≤ _ / _
      apply (le_div_iff₀ (add_pos hP hq)).2
      nlinarith only [mul_le_mul_of_nonneg_left hPQ hP.le]
    · exact (hcombine r hr z η a v (hη.le.trans he)).trans (parallelSum_damping hP hq hd
        (hbulk r η a hr hrR he (abs_le.mp ha).1) (exteriorProfile_growth hc (hη.le.trans he) ha hv hr z) hdom)

end Cowling.Weak
