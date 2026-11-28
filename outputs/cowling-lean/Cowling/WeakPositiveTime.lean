module

public import Cowling.WeakPoloidalAmpere
public import Cowling.WeakTime

@[expose] public section

/-! The positive-part energy has a derivative on the scalar Hilbert pivot.
Forward time averaging gives an integrated chain rule for the recovered trajectory. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Cowling.Weak

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The positive energy is one half of the squared norm of the positive part. -/
def positiveEnergy (u : Lp ℝ 2 μ) : ℝ := ‖Lp.posPart u‖^2/2

theorem positiveEnergy_continuous : Continuous (positiveEnergy (μ := μ)) :=
  (Lp.continuous_posPart.norm.pow 2).div_const 2

theorem positive_energy_scalar_remainder (a b : ℝ) :
    0 ≤ (max b 0)^2/2-(max a 0)^2/2-max a 0*(b-a) ∧
    (max b 0)^2/2-(max a 0)^2/2-max a 0*(b-a) ≤ (b-a)^2/2 := by
  rcases le_total a 0 with h|h <;> rcases le_total b 0 with k|k
  · simp [max_eq_right h,max_eq_right k]; positivity
  · rw [max_eq_right h,max_eq_left k]; constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg h k,sq_nonneg a,sq_nonneg b]
  · rw [max_eq_left h,max_eq_right k]; constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos h k,sq_nonneg a,sq_nonneg b]
  · rw [max_eq_left h,max_eq_left k]; constructor <;> nlinarith [sq_nonneg (b-a)]

/-- The Taylor remainder is positive and at most half the squared L² increment,
with no exclusion of points at which the original scalar vanishes. -/
theorem positiveEnergy_remainder (u v : Lp ℝ 2 μ) :
    let R := positiveEnergy v-positiveEnergy u-inner ℝ (Lp.posPart u) (v-u)
    0 ≤ R ∧ R ≤ ‖v-u‖^2/2 := by
  let q := Lp.posPart u
  let p := Lp.posPart v
  let h := v-u
  have hi (w : Lp ℝ 2 μ) := (memLp_two_iff_integrable_sq (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
  let e := fun x => (p x)^2-(q x)^2-2*inner ℝ (q x) (h x)
  have hei : Integrable e μ := ((hi p).sub (hi q)).sub ((L2.integrable_inner q h).const_mul 2)
  have he : ∫ x, e x ∂μ = 2*(positiveEnergy v-positiveEnergy u-inner ℝ q h) := by
    dsimp only [e]
    rw [integral_sub (f := fun x => (p x)^2-(q x)^2) ((hi p).sub (hi q)) ((L2.integrable_inner q h).const_mul 2),
      integral_sub (hi p) (hi q),integral_const_mul,←real_L2_norm_sq,←real_L2_norm_sq,←L2.inner_def]
    unfold positiveEnergy; dsimp only [p,q]; ring
  have hb : ∀ᵐ x ∂μ, 0 ≤ e x ∧ e x ≤ (h x)^2 := by
    filter_upwards [Lp.coeFn_posPart u,Lp.coeFn_posPart v,Lp.coeFn_sub v u] with x hu hv hh
    change q x = _ at hu
    change p x = _ at hv
    change h x = v x-u x at hh
    have hx := positive_energy_scalar_remainder (u x) (v x)
    dsimp only [e]; rw [hu,hv,hh,Real.inner_apply]
    constructor <;> linarith only [hx.1,hx.2]
  have h₀ := integral_nonneg_of_ae (hb.mono (fun _ z => z.1))
  have h₁ := integral_mono_ae hei (hi h) (hb.mono (fun _ z => z.2))
  rw [he] at h₀ h₁
  rw [←real_L2_norm_sq h] at h₁
  change 0 ≤ positiveEnergy v-positiveEnergy u-inner ℝ q h ∧ _ ≤ ‖h‖^2/2
  constructor <;> linarith only [h₀,h₁]

theorem positiveEnergy_hasFDerivAt (u : Lp ℝ 2 μ) :
    HasFDerivAt positiveEnergy (innerSL ℝ (Lp.posPart u)) u := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro q hq
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) hq] with h hh
  have hn : ‖h‖ < q := by simpa [Metric.mem_ball,dist_zero_right] using hh
  have he := positiveEnergy_remainder u (u+h)
  dsimp only at he
  rw [add_sub_cancel_left] at he
  change |positiveEnergy (u+h)-positiveEnergy u-inner ℝ (Lp.posPart u) h| ≤ q*‖h‖
  rw [abs_of_nonneg he.1]
  exact he.2.trans (by nlinarith only [sq_nonneg ‖h‖,mul_le_mul_of_nonneg_right hn.le (norm_nonneg h)])

/-- A bounded spatial multiplier defines a continuous linear observation on the scalar pivot. -/
def scalarMultiplier (m : X → ℝ) (hm : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, |m x| ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let F (u : Lp ℝ 2 μ) := multiplyL2 m u hm hb
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := F
    map_add' := by
      intro a b; apply Lp.ext
      filter_upwards [multiplyL2_ae m (a+b) hm hb,multiplyL2_ae m a hm hb,multiplyL2_ae m b hm hb,
        Lp.coeFn_add a b,Lp.coeFn_add (F a) (F b)] with x h ha hc hi ho
      change F (a+b) x = _ at h
      change F a x = _ at ha
      change F b x = _ at hc
      rw [h,ho,hi,Pi.add_apply,Pi.add_apply,ha,hc,mul_add]
    map_smul' := by
      intro k a; apply Lp.ext
      filter_upwards [multiplyL2_ae m (k • a) hm hb,multiplyL2_ae m a hm hb,Lp.coeFn_smul k a,
        Lp.coeFn_smul k (F a)] with x h ha hi ho
      change F (k • a) x = _ at h
      change F a x = _ at ha
      change F (k • a) x = (k • F a) x
      rw [h,ho,hi,Pi.smul_apply,Pi.smul_apply,ha,smul_eq_mul,smul_eq_mul]; ring }
  apply L.mkContinuous M
  intro u
  change ‖F u‖ ≤ M*‖u‖
  rw [←Real.norm_of_nonneg hM,←norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [multiplyL2_ae m u hm hb,Lp.coeFn_smul M u,hb] with x hx hs hm'
  change F u x = _ at hx
  rw [hx,hs,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hm' (abs_nonneg _)

theorem positivePoloidalJet_angular (j : PoloidalJet) : positivePoloidalJet j 2 = Lp.posPart (j 2) := by
  apply Lp.ext
  filter_upwards [positivePoloidalJet_ae j 2,Lp.coeFn_posPart (j 2),
    ae_restrict_mem isOpen_meridianHalf.measurableSet] with p h₁ h₂ hp
  have hr : 0 < p.1 := hp
  have hpos := Real.sqrt_pos.mpr hr
  rw [h₁,h₂]; unfold positiveIndicator poloidalValue
  by_cases h : 0 < j 2 p
  · simp [mul_pos hpos h,max_eq_left h.le]
  · have hn := mul_nonpos_of_nonneg_of_nonpos hpos.le (le_of_not_gt h)
    simp [not_lt.mpr hn,max_eq_right (le_of_not_gt h)]

/-- Along a forward average of a weak solution the positive part pairs with the
actual time difference quotient. A differentiable scalar offset permits moving barriers. -/
theorem solution_positive_time_chain {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) (S : Field →L[ℝ] Lp ℝ 2 μ) (H : Lp ℝ 2 μ)
    {a : ℝ → ℝ} {a' t h : ℝ} (ha : HasDerivAt a a' t) (ht : 0 < t) (hh : 0 < h) :
    let w := fun s => S (timeMean h B s)-a s • H
    HasDerivAt (fun s => positiveEnergy (w s))
      (inner ℝ (Lp.posPart (w t)) (S (h⁻¹ • (B (t+h)-B t))-a' • H)) t := by
  have hd := (S.hasFDerivAt.comp_hasDerivAt t (timeMean_hasDerivAt sol.continuous hh ht)).sub (ha.smul_const H)
  exact (positiveEnergy_hasFDerivAt _).comp_hasDerivAt t hd

/-- The integrals of the regularized time pairings converge to the endpoint
increment of the positive energy of the original continuous weak trajectory. -/
theorem solution_positive_time_integral_limit {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) (S : Field →L[ℝ] Lp ℝ 2 μ) (H : Lp ℝ 2 μ)
    {a a' : ℝ → ℝ} (ha : ∀ r, HasDerivAt a (a' r) r) (hc : Continuous a')
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun h : ℝ => ∫ r in s..t, inner ℝ
      (Lp.posPart (S (timeMean h B r)-a r • H)) (S (h⁻¹ • (B (r+h)-B r))-a' r • H))
      (𝓝[>] 0) (𝓝 (positiveEnergy (S (B t)-a t • H)-positiveEnergy (S (B s)-a s • H))) := by
  have hac := continuous_iff_continuousAt.mpr (fun r => (ha r).continuousAt)
  have hpos (r) (hr : r ∈ uIcc s t) : 0 < r := hs.trans_le ((uIcc_of_le hst ▸ hr : r ∈ Icc s t).1)
  have he (h : ℝ) (hh : 0 < h) :
      (∫ r in s..t, inner ℝ (Lp.posPart (S (timeMean h B r)-a r • H))
        (S (h⁻¹ • (B (r+h)-B r))-a' r • H)) =
        positiveEnergy (S (timeMean h B t)-a t • H)-positiveEnergy (S (timeMean h B s)-a s • H) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => solution_positive_time_chain sol S H (ha r) (hpos r hr) hh)
    apply ContinuousOn.intervalIntegrable
    have hB : ContinuousOn B (uIcc s t) := sol.continuous.mono (fun r hr => (hpos r hr).le)
    have hBs : ContinuousOn (fun r => B (r+h)) (uIcc s t) := sol.continuous.comp
      ((continuous_id.add continuous_const).continuousOn) (fun r hr => (add_pos (hpos r hr) hh).le)
    have hmean : ContinuousOn (timeMean h B) (uIcc s t) :=
      fun r hr => (timeMean_hasDerivAt sol.continuous hh (hpos r hr)).continuousAt.continuousWithinAt
    have hw : ContinuousOn (fun r => S (timeMean h B r)-a r • H) (uIcc s t) :=
      (S.continuous.comp_continuousOn hmean).sub (hac.smul (continuous_const (y := H))).continuousOn
    have hΔ : ContinuousOn (fun r => h⁻¹ • (B (r+h)-B r)) (uIcc s t) :=
      (continuousOn_const (c := h⁻¹)).smul (hBs.sub hB)
    have hv : ContinuousOn (fun r => S (h⁻¹ • (B (r+h)-B r))-a' r • H) (uIcc s t) :=
      (S.continuous.comp_continuousOn hΔ).sub (hc.smul (continuous_const (y := H))).continuousOn
    exact (Lp.continuous_posPart.comp_continuousOn hw).inner hv
  have hlim (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun h => positiveEnergy (S (timeMean h B r)-a r • H))
      (𝓝[>] 0) (𝓝 (positiveEnergy (S (B r)-a r • H))) :=
    positiveEnergy_continuous.continuousAt.tendsto.comp
      (((S.continuous.tendsto _).comp (timeMean_tendsto sol.continuous hr)).sub_const _)
  apply ((hlim t (hs.le.trans hst)).sub (hlim s hs.le)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh using (he h hh).symm

/-- On a bounded conductor the radial multiplier converts the angular jet entry
to the physical volume pivot. Its positive part is the same spatially admissible
positive jet, restricted and multiplied by the radius. -/
theorem positive_conductor_observation {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    {R : ℝ} (hR : 0 ≤ R) (hbd : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 ≤ R) :
    ∃ S : MeridianL2 →L[ℝ] MeridianL2, ∀ j : PoloidalJet,
      (S (j 2) =ᵐ[volume.restrict meridianHalf] fun p => D.indicator Prod.fst p*j 2 p) ∧
      Lp.posPart (S (j 2)) = S (positivePoloidalJet j 2) := by
  let m : ℝ × ℝ → ℝ := D.indicator Prod.fst
  have hm : Measurable m := measurable_fst.indicator hD
  have hb (p) : 0 ≤ m p ∧ |m p| ≤ R := by
    by_cases hp : p ∈ D
    · simpa [m,hp,abs_of_nonneg (hbd p hp).1] using hbd p hp
    · simp [m,hp,hR]
  let S : MeridianL2 →L[ℝ] MeridianL2 := scalarMultiplier m hm.aestronglyMeasurable hR (ae_of_all _ (fun p => (hb p).2))
  have hS (v : MeridianL2) : S v =ᵐ[volume.restrict meridianHalf] fun p => m p*v p :=
    multiplyL2_ae m v hm.aestronglyMeasurable (ae_of_all _ (fun p => (hb p).2))
  refine ⟨S,fun j => ⟨hS _,?_⟩⟩
  rw [positivePoloidalJet_angular]
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (S (j 2)),hS (j 2),hS (Lp.posPart (j 2)),Lp.coeFn_posPart (j 2)]
    with p ha hi ho hj
  rw [ha,hi,ho,hj,mul_max_of_nonneg _ _ (hb p).1,mul_zero]

/-- This time test uses the actual positive jet of the recovered potential above
a moving transmission barrier. Its limiting integrated time term is the positive
conductor energy increment for the original weak solution. -/
theorem recovered_positive_part_time_test {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {k d R : ℝ} (hk : 0 < k) (hd : 0 < d)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hR : 0 ≤ R) (hbd : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 ≤ R) :
    ∃ (P : Field →L[ℝ] poloidalEnergySpace) (S : MeridianL2 →L[ℝ] MeridianL2) (H : PoloidalJet),
      (∀ b v, inner ℝ (cylindricalCurl (P b)) (cylindricalCurl v) = inner ℝ b (cylindricalCurl v)) ∧
      (∀ j : PoloidalJet, S (j 2) =ᵐ[volume.restrict meridianHalf] fun p => D.indicator Prod.fst p*j 2 p) ∧
      RepresentsPoloidalJet (fun p => transmissionBarrier k d p.1 p.2) H ∧
      ∀ (a a' : ℝ → ℝ), (∀ r, HasDerivAt a (a' r) r) → Continuous a' → ∀ s t, 0 < s → s ≤ t →
      let j := fun h r => (P (timeMean h B r)).val-a r • H
      (∀ h r, positivePoloidalJet (j h r) ∈ positivePoloidalTests) ∧
      Tendsto (fun h : ℝ => ∫ r in s..t, inner ℝ (S (positivePoloidalJet (j h r) 2))
        (S ((P (h⁻¹ • (B (r+h)-B r))).val 2)-a' r • S (H 2))) (𝓝[>] 0)
        (𝓝 (positiveEnergy (S ((P (B t)).val 2)-a t • S (H 2))-
          positiveEnergy (S ((P (B s)).val 2)-a s • S (H 2)))) := by
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  obtain ⟨S,hS⟩ := positive_conductor_observation hD hR hbd
  obtain ⟨H,hH,hpos⟩ := transmission_barrier_positive_part hk hd
  refine ⟨P,S,H,hP,fun j => (hS j).1,hH,?_⟩
  intro a a' ha hc s t hs hst
  refine ⟨fun h r => (hpos _ (P (timeMean h B r)).property (a r)).1,?_⟩
  let T := S.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => MeridianL2) 2).comp
    (poloidalEnergySpace.subtypeL.comp P))
  have he (h r) : S (positivePoloidalJet ((P (timeMean h B r)).val-a r • H) 2) =
      Lp.posPart (T (timeMean h B r)-a r • S (H 2)) := by
    rw [←(hS _).2]
    change Lp.posPart (S ((P (timeMean h B r)).val 2-a r • H 2)) = _
    rw [map_sub,map_smul]; rfl
  simp only [he]
  exact solution_positive_time_integral_limit sol T (S (H 2)) ha hc hs hst

end Cowling.Weak
