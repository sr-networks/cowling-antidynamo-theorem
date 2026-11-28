module

public import Cowling.WeakEnergy
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! The convex regularization of unsigned toroidal mass works on the infinite
meridional measure and includes finite-capacity cavity degrees of freedom. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cowling.Weak

/-- Subtracting the value at zero makes regularized unsigned mass integrable even
when the meridional measure of the conductor is infinite. -/
def massDensity (ε r : ℝ) := Real.sqrt (r^2 + ε^2) - ε

/-- The first derivative of the regularized unsigned mass is the scalar test multiplier. -/
def massSlope (ε r : ℝ) := r / Real.sqrt (r^2 + ε^2)

/-- The curvature of the regularization is nonnegative and multiplies the diffusion term. -/
def massCurvature (ε r : ℝ) := ε^2 / (Real.sqrt (r^2 + ε^2))^3

theorem massDensity_hasDerivAt {ε : ℝ} (he : 0 < ε) (r : ℝ) :
    HasDerivAt (massDensity ε) (massSlope ε r) r ∧
      HasDerivAt (massSlope ε) (massCurvature ε r) r := by
  let S := Real.sqrt (r^2 + ε^2)
  have hpos : 0 < r^2 + ε^2 := by positivity
  have hs : 0 < S := Real.sqrt_pos.mpr hpos
  have hsq : S^2 = r^2 + ε^2 := Real.sq_sqrt hpos.le
  have hd : HasDerivAt (fun y => Real.sqrt (y^2 + ε^2)) (r/S) r := by
    convert! (((hasDerivAt_pow 2 r).add_const (ε^2)).sqrt hpos.ne') using 1
    dsimp [S]
    field_simp
  refine ⟨hd.sub_const ε, ?_⟩
  convert! (hasDerivAt_id' r).fun_div hd hs.ne' using 1
  change ε^2/S^3 = (1*S-r*(r/S))/S^2
  field_simp
  nlinarith only [hsq]

theorem massSlope_bounds {ε : ℝ} (he : 0 < ε) (r : ℝ) :
    |massSlope ε r| ≤ 1 ∧ |massSlope ε r| ≤ ε⁻¹ * |r| := by
  let S := Real.sqrt (r^2+ε^2)
  have hs : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hsq : S^2 = r^2+ε^2 := Real.sq_sqrt (by positivity)
  have h₁ : |r| ≤ S := by nlinarith only [sq_abs r, sq_nonneg ε, hs, hsq, abs_nonneg r]
  have h₂ : ε ≤ S := by nlinarith only [sq_nonneg r, he, hs, hsq]
  change |r/S| ≤ 1 ∧ |r/S| ≤ _
  rw [abs_div, abs_of_pos hs]
  exact ⟨(div_le_one hs).2 h₁, by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ he h₂) (abs_nonneg _)⟩

/-- A global quadratic Taylor bound, uniform in the base point, gives the energy-space
chain rule without an integrability requirement on constant functions. -/
theorem massDensity_remainder {ε : ℝ} (he : 0 < ε) (r s : ℝ) :
    0 ≤ massDensity ε s - massDensity ε r - massSlope ε r*(s-r) ∧
      massDensity ε s - massDensity ε r - massSlope ε r*(s-r) ≤ (s-r)^2/(2*ε) := by
  let R := Real.sqrt (r^2+ε^2)
  let S := Real.sqrt (s^2+ε^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hr : R^2 = r^2+ε^2 := Real.sq_sqrt (by positivity)
  have hs : S^2 = s^2+ε^2 := Real.sq_sqrt (by positivity)
  have heR : ε ≤ R := by nlinarith only [hr, hR, he, sq_nonneg r]
  have hc : r*s + ε^2 ≤ R*S := by
    have hsq : (R*S)^2 - (r*s+ε^2)^2 = ε^2*(r-s)^2 := by rw [mul_pow, hr, hs]; ring
    nlinarith only [hsq, mul_nonneg (sq_nonneg ε) (sq_nonneg (r-s)), mul_pos hR hS]
  let D := massDensity ε s - massDensity ε r - massSlope ε r*(s-r)
  have hlin : R*D = R*S-r*s-ε^2 := by
    change R*(S-ε-(R-ε)-r/R*(s-r)) = _
    field_simp
    nlinarith only [hr, congrArg (R * ·) hr]
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right (by linarith only [hc,hlin] : 0 ≤ R*D) hR
  change 0 ≤ D ∧ D ≤ _
  refine ⟨hD, (le_div_iff₀ (by positivity)).2 ?_⟩
  nlinarith only [sq_nonneg (S-R), hr, hs, hlin, mul_le_mul_of_nonneg_right heR hD]

/-- The regularized density converges to absolute value and is dominated by it. -/
theorem massDensity_bounds {ε : ℝ} (he : 0 < ε) (r : ℝ) :
    0 ≤ massDensity ε r ∧ massDensity ε r ≤ |r| ∧ massDensity ε r ≤ r^2 / (2*ε) := by
  have h := massDensity_remainder he 0 r
  have h0 : massDensity ε 0 = 0 := by simp [massDensity, Real.sqrt_sq he.le]
  have hs := Real.sq_sqrt (show 0 ≤ r^2+ε^2 by positivity)
  simp only [h0, massSlope, zero_div, zero_mul, sub_zero] at h
  refine ⟨h.1, ?_, h.2⟩
  unfold massDensity
  nlinarith only [hs, sq_abs r, abs_nonneg r, mul_nonneg (abs_nonneg r) he.le,
    Real.sqrt_nonneg (r^2+ε^2), he]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The regularized mass is a function on the scalar L² pivot space for any measure,
including a meridional volume measure together with cavity atoms. -/
def weightedMass (μ : Measure X) (ε : ℝ) (W : X → ℝ) (u : Lp ℝ 2 μ) : ℝ :=
  ∫ x, W x * massDensity ε (u x) ∂μ

theorem weightedMass_integrable {ε M : ℝ} (he : 0 < ε) {W : X → ℝ}
    (hm : AEStronglyMeasurable W μ) (hw : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ M) (u : Lp ℝ 2 μ) :
    Integrable (fun x => W x * massDensity ε (u x)) μ := by
  have hu := Lp.memLp u
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hc : Continuous (massDensity ε) := by unfold massDensity; fun_prop
  apply (hi.const_mul (M/(2*ε))).mono' (hm.mul (hc.comp_aestronglyMeasurable hu.aestronglyMeasurable))
  filter_upwards [hw] with x hx
  obtain ⟨h₀,_,h₂⟩ := massDensity_bounds he (u x)
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 h₀), Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ M*((u x)^2/(2*ε)) := mul_le_mul hx.2 h₂ h₀ (hx.1.trans hx.2)
    _ = _ := by ring

theorem weightedSlope_memLp {ε M : ℝ} (he : 0 < ε) {W : X → ℝ}
    (hm : AEStronglyMeasurable W μ) (hw : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ M) (u : Lp ℝ 2 μ) :
    MemLp (fun x => W x * massSlope ε (u x)) 2 μ := by
  have hu := Lp.memLp u
  have hc : Continuous (massSlope ε) := continuous_iff_continuousAt.mpr
    (fun r => (massDensity_hasDerivAt he r).2.continuousAt)
  apply (hu.norm.const_mul (M*ε⁻¹)).mono' (hm.mul (hc.comp_aestronglyMeasurable hu.aestronglyMeasurable))
  filter_upwards [hw] with x hx
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul hx.2 (massSlope_bounds he _).2 (abs_nonneg _) (hx.1.trans hx.2)

/-- The weighted density has an actual Fréchet derivative on L². Its representing
field is the weighted sign regularization. The bound controls the remainder in the
full pivot norm, even when the pivot measure has infinite mass. -/
theorem weightedMass_hasFDerivAt {ε M : ℝ} (he : 0 < ε) (hM : 0 ≤ M) {W : X → ℝ}
    (hm : AEStronglyMeasurable W μ) (hw : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ M) (u : Lp ℝ 2 μ) :
    ∃ g : Lp ℝ 2 μ, (g =ᵐ[μ] fun x => W x * massSlope ε (u x)) ∧
      (∀ v : Lp ℝ 2 μ, |weightedMass μ ε W v - weightedMass μ ε W u - inner ℝ g (v-u)| ≤
        M/(2*ε)*‖v-u‖^2) ∧ HasFDerivAt (weightedMass μ ε W) (innerSL ℝ g) u := by
  have hg := weightedSlope_memLp he hm hw u
  let g : Lp ℝ 2 μ := hg.toLp _
  have hrep : g =ᵐ[μ] fun x => W x * massSlope ε (u x) := hg.coeFn_toLp
  let C := M/(2*ε)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrem (v : Lp ℝ 2 μ) :
      |weightedMass μ ε W v - weightedMass μ ε W u - inner ℝ g (v-u)| ≤ C*‖v-u‖^2 := by
    let δ := v-u
    let e := fun x => W x*massDensity ε (v x) - W x*massDensity ε (u x) - inner ℝ (g x) (δ x)
    have hei : Integrable e μ := ((weightedMass_integrable he hm hw v).sub
      (weightedMass_integrable he hm hw u)).sub (L2.integrable_inner g δ)
    have hδ := (memLp_two_iff_integrable_sq_norm (Lp.memLp δ).aestronglyMeasurable).1 (Lp.memLp δ)
    have heq : weightedMass μ ε W v - weightedMass μ ε W u - inner ℝ g δ = ∫ x, e x ∂μ := by
      rw [L2.inner_def, weightedMass, weightedMass, ← integral_sub
        (weightedMass_integrable he hm hw v) (weightedMass_integrable he hm hw u),
        ← integral_sub _ (L2.integrable_inner g δ)]
      exact (weightedMass_integrable he hm hw v).sub (weightedMass_integrable he hm hw u)
    have hpt : ∀ᵐ x ∂μ, 0 ≤ e x ∧ e x ≤ C*‖δ x‖^2 := by
      filter_upwards [hrep, Lp.coeFn_sub v u, hw] with x hx hd hW
      have hh := massDensity_remainder he (u x) (v x)
      change δ x = v x-u x at hd
      dsimp only [e]
      rw [hx, hd, Real.inner_apply, Real.norm_eq_abs, sq_abs]
      constructor
      · nlinarith only [mul_nonneg hW.1 hh.1]
      · have hle := mul_le_mul hW.2 hh.2 hh.1 hM
        dsimp [C]
        simp only [div_eq_mul_inv] at hle ⊢
        linarith only [hle]
    rw [show v-u = δ from rfl, heq, abs_of_nonneg (integral_nonneg_of_ae (hpt.mono fun _ h => h.1))]
    calc
      _ ≤ ∫ x, C*‖δ x‖^2 ∂μ := integral_mono_ae hei (hδ.const_mul C) (hpt.mono fun _ h => h.2)
      _ = C*‖δ‖^2 := by
        rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
  refine ⟨g,hrep,hrem,hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  apply Asymptotics.isLittleO_iff.mpr
  intro q hq
  have hd : 0 < q/(C+1) := div_pos hq (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) hd] with h hh
  have hnorm : ‖h‖ < q/(C+1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hsmall := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp hnorm
  have hquad : C*‖h‖ ≤ q := by linarith only [hsmall, norm_nonneg h]
  have hb := hrem (u+h)
  rw [add_sub_cancel_left] at hb
  change |weightedMass μ ε W (u+h) - weightedMass μ ε W u - inner ℝ g h| ≤ q*‖h‖
  exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_right hquad (norm_nonneg h)])

/-- The drift term that contains the derivative of the sign multiplier is absorbed
by diffusion up to a multiple of the curvature defect. -/
theorem toroidal_absorb_drift {W η ε : ℝ} (hW : 0 ≤ W) (hη : 0 < η) (he : 0 < ε)
    (A speed grad : ℝ) :
    W * massCurvature ε A * (speed * A * grad - η * grad^2) ≤
      W * (speed^2 / (2*η)) * (A^2 * massCurvature ε A) -
      W * massCurvature ε A * η/2 * grad^2 := by
  have hc : 0 ≤ massCurvature ε A := by unfold massCurvature; positivity
  have h := mul_nonneg (mul_nonneg hW hc) (sq_nonneg (speed*A-η*grad))
  field_simp
  nlinarith only [h]

/-- Regularized unsigned mass converges in the integral for every integrable density.
The measure may be the meridional measure in space or its product with time. -/
theorem weighted_unsigned_mass_limit {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) {A W : X → ℝ}
    (hA : AEStronglyMeasurable A μ) (hW : AEStronglyMeasurable W μ)
    (hI : Integrable (fun x => |W x| * |A x|) μ) :
    Tendsto (fun n => ∫ x, W x * massDensity (ε n) (A x) ∂μ)
      atTop (𝓝 (∫ x, W x * |A x| ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |W x| * |A x|) ?_ hI ?_ ?_
  · intro n
    have hc : Continuous (massDensity (ε n)) := by unfold massDensity; fun_prop
    exact hW.mul (hc.comp_aestronglyMeasurable hA)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (massDensity_bounds (he n) _).1]
    exact mul_le_mul_of_nonneg_left (massDensity_bounds (he n) _).2.1 (abs_nonneg _)
  · filter_upwards with x
    have hc : Continuous (fun y : ℝ => massDensity y (A x)) := by unfold massDensity; fun_prop
    simpa [Function.comp_def, massDensity, Real.sqrt_sq_eq_abs] using
      (tendsto_const_nhds (x := W x)).mul (hc.continuousAt.tendsto.comp hlim)

/-- The singular drift remainder vanishes in L¹, including at zeros of the amplitude. -/
theorem toroidal_curvature_defect_limit {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) {A : X → ℝ} (hA : Integrable A μ) :
    Tendsto (fun n => ∫ x, (A x)^2 * massCurvature (ε n) (A x) ∂μ) atTop (𝓝 0) := by
  have hc (n : ℕ) : Continuous (fun y => y^2 * massCurvature (ε n) y) := by
    unfold massCurvature
    have hp := he n
    fun_prop (disch := intros; positivity)
  rw [← integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => (A x)^2 * massCurvature (ε n) (A x)) (f := fun _ => (0 : ℝ))
    (fun x => |A x|) (fun n => (hc n).comp_aestronglyMeasurable hA.aestronglyMeasurable) hA.abs ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold massCurvature; positivity)]
    simpa only [massCurvature, div_eq_mul_inv, mul_assoc] using kato_drift_defect_le_abs (A x) (he n)
  · filter_upwards with x
    by_cases hz : A x = 0
    · simp [hz]
    have hsq : (A x)^2 ≠ 0 := pow_ne_zero 2 hz
    have hc' : ContinuousAt (fun y : ℝ => (A x)^2 * massCurvature y (A x)) 0 := by
      unfold massCurvature
      fun_prop (disch := simp [Real.sqrt_ne_zero', sq_pos_of_ne_zero hz])
    simpa [Function.comp_def, massCurvature] using hc'.tendsto.comp hlim

/-- The weighted time chain rule on differentiable bulk and cavity curves includes
the storage term of each cavity, with its own capacity and its matching test value. -/
theorem toroidal_bulk_cavity_chain {n : ℕ} {ε M R t : ℝ} (he : 0 < ε) (hM : 0 ≤ M)
    {W : X → ℝ} (hm : AEStronglyMeasurable W μ) (hw : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ M)
    {u : ℝ → Lp ℝ 2 μ} {du : Lp ℝ 2 μ} (hu : HasDerivAt u du t)
    (h : Fin n → ℝ) {C : Fin n → ℝ → ℝ} {dC : Fin n → ℝ}
    (hC : ∀ j, HasDerivAt (C j) (dC j) t) :
    ∃ g : Lp ℝ 2 μ, (g =ᵐ[μ] fun x => W x * massSlope ε (u t x)) ∧
      HasDerivAt (fun s => weightedMass μ ε W (u s) + ∑ j, R*h j*massDensity ε (C j s))
        (inner ℝ g du + ∑ j, R*h j*massSlope ε (C j t)*dC j) t := by
  obtain ⟨g, hg, _, hder⟩ := weightedMass_hasFDerivAt he hM hm hw (u t)
  refine ⟨g, hg, (hder.comp_hasDerivAt t hu).add ?_⟩
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [Function.comp_apply, mul_assoc] using
    (((massDensity_hasDerivAt he (C j t)).1.comp t (hC j)).const_mul (R*h j))

/-- This is the capacity-weighted damping estimate after spatial integration by parts.
Its boundary coefficients are the outward fluxes of the weight. The same positive
rate controls the bulk mass and every individual cavity mass. -/
theorem toroidal_bulk_cavity_damping {n : ℕ} {δ R : ℝ} {W b F : X → ℝ}
    (hF : ∀ᵐ x ∂μ, 0 ≤ F x) (hb : ∀ᵐ x ∂μ, b x ≤ -δ * W x)
    (hib : Integrable (fun x => b x * F x) μ) (hiW : Integrable (fun x => W x * F x) μ)
    (h θ N : Fin n → ℝ) (hN : ∀ j, 0 ≤ N j) (hflux : ∀ j, δ*R*h j ≤ θ j) :
    (∫ x, b x * F x ∂μ) - ∑ j, θ j*N j ≤
      -δ * ((∫ x, W x * F x ∂μ) + ∑ j, R*h j*N j) := by
  have hbulk : (∫ x, b x*F x ∂μ) ≤ -δ * ∫ x, W x*F x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hib (hiW.const_mul _)
    filter_upwards [hF, hb] with x hx hx'
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hx' hx
  have hnode : δ * ∑ j, R*h j*N j ≤ ∑ j, θ j*N j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hflux j) (hN j)
  linarith only [hbulk,hnode]

/-- The transport factor tends to absolute value in the weighted integral. Together
with the density limit this removes the mismatch between the two drift multipliers. -/
theorem toroidal_transport_limit {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) {A W : X → ℝ}
    (hA : AEStronglyMeasurable A μ) (hW : AEStronglyMeasurable W μ)
    (hI : Integrable (fun x => |W x| * |A x|) μ) :
    Tendsto (fun n => ∫ x, W x * (A x * massSlope (ε n) (A x) - massDensity (ε n) (A x)) ∂μ)
      atTop (𝓝 0) := by
  have hm (n : ℕ) : Continuous (fun r => r*massSlope (ε n) r - massDensity (ε n) r) := by
    have hs : Continuous (massSlope (ε n)) := continuous_iff_continuousAt.mpr
      (fun r => (massDensity_hasDerivAt (he n) r).2.continuousAt)
    have hd : Continuous (massDensity (ε n)) := by unfold massDensity; fun_prop
    exact (continuous_id.mul hs).sub hd
  rw [← integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun x => 2*(|W x| * |A x|))
    (fun n => hW.mul ((hm n).comp_aestronglyMeasurable hA)) (hI.const_mul 2) ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    have hD := massDensity_bounds (he n) (A x)
    have hS := massSlope_bounds (he n) (A x)
    have h := abs_sub (A x*massSlope (ε n) (A x)) (massDensity (ε n) (A x))
    rw [abs_mul, abs_of_nonneg hD.1] at h
    have ht := mul_le_mul_of_nonneg_left hS.1 (abs_nonneg (A x))
    have hbd : |A x*massSlope (ε n) (A x)-massDensity (ε n) (A x)| ≤ 2*|A x| := by
      linarith only [h,ht,hD.2.1]
    nlinarith only [mul_le_mul_of_nonneg_left hbd (abs_nonneg (W x))]
  · filter_upwards with x
    by_cases hz : A x = 0
    · simp [hz,massDensity,Real.sqrt_sq (he _).le]
    have hc : ContinuousAt (fun y : ℝ => W x*(A x*massSlope y (A x)-massDensity y (A x))) 0 := by
      unfold massSlope massDensity
      fun_prop (disch := simp [Real.sqrt_ne_zero',sq_pos_of_ne_zero hz])
    have hid : A x*(A x/|A x|) = |A x| := by
      field_simp [abs_ne_zero.mpr hz]
      nlinarith only [sq_abs (A x)]
    simpa [Function.comp_def, massSlope, massDensity, Real.sqrt_sq_eq_abs, hid] using hc.tendsto.comp hlim

end Cowling.Weak
