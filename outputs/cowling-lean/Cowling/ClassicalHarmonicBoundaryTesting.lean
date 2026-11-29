module

public import Cowling.ClassicalHarmonicTraceDensity
public import Cowling.ClassicalBoundaryForcing
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- On a finite measure space, square-norm convergence gives convergence
of each power norm with exponent between one and two. -/
theorem finite_measure_power_norm_limit {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : ℕ → α → ℝ} {g : α → ℝ} {q : ℝ} (hq : 1 ≤ q) (h₂ : q ≤ 2)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) ν) (hg : MemLp g (ENNReal.ofReal q) ν)
    (lim : Tendsto (fun n => eLpNorm (fun x => f n x-g x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, |f n x|^q ∂ν)^(1/q)) atTop (𝓝 ((∫ x, |g x|^q ∂ν)^(1/q))) := by
  let p := ENNReal.ofReal q
  have hq₀ := zero_lt_one.trans_le hq
  let : Fact (1 ≤ p) := ⟨by simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  have p2 : p ≤ 2 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h₂
  let c := ν univ^(1/q-1/2)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq₀ h₂)) (measure_ne_top ν univ)
  have pre := ENNReal.Tendsto.mul_const lim (Or.inr hc)
  have lp : Tendsto (fun n => ((hf n).toLp (f n) : Lp ℝ p ν)) atTop (𝓝 (hg.toLp g)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞))) (by simpa only [zero_mul] using pre) (fun _ => bot_le)
    intro n
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ p2 ((hf n).sub hg).aestronglyMeasurable
    simpa only [p,ENNReal.toReal_ofReal hq₀.le,ENNReal.toReal_ofNat,c,Pi.sub_def] using h
  have normeq {b : α → ℝ} (hm : MemLp b p ν) : ‖hm.toLp b‖ = (∫ x, |b x|^q ∂ν)^(1/q) := by
    rw [Lp.norm_toLp,toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq₀).ne' ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hq₀.le,Real.norm_eq_abs,one_div]
  simpa only [normeq] using lp.norm

/-- The boundary pairing bound extends from smooth exterior harmonic tests
to every continuously differentiable wall datum by the energy approximation. -/
theorem ConductorWallArea.pair_bound_from_harmonic_tests {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {g : E 5 → ℝ} (hg : Continuous g) {q k : ℝ}
    (hq : 1 ≤ q) (h₂ : q ≤ 2)
    (bound : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile G b) →
      |∫ x, b x*g x ∂(A.measure : Measure (E 5))| ≤ k*(∫ x, |b x|^q ∂(A.measure : Measure (E 5)))^(1/q))
    (F : E 5 → ℝ) (hF : ContDiff ℝ 1 F) :
    |∫ x, F x*g x ∂(A.measure : Measure (E 5))| ≤ k*(∫ x, |F x|^q ∂(A.measure : Measure (E 5)))^(1/q) := by
  let ν : Measure (E 5) := A.measure
  obtain ⟨b,profiles,lim⟩ := A.harmonic_trace_density ho hb hF
  have m {f : E 5 → ℝ} (h : Continuous f) (p : ℝ≥0∞) : MemLp f p ν := A.continuous_memLp hb h p
  let gv := (m hg 2).toLp g
  have pair {f : E 5 → ℝ} (h : Continuous f) : inner ℝ ((m h 2).toLp f) gv = ∫ x, f x*g x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(m h 2).coeFn_toLp,(m hg 2).coeFn_toLp] with x hx hy
    change gv x = g x at hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  have l : Tendsto (fun n => (m (profiles n).1.continuous 2).toLp (b n)) atTop (𝓝 ((m hF.continuous 2).toLp F)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' ..).mpr lim
  have left := (l.inner (𝕜 := ℝ) (tendsto_const_nhds (x := gv))).abs
  rw [pair hF.continuous] at left
  have left' := left.congr (fun n => congrArg abs (pair (profiles n).1.continuous))
  have right := finite_measure_power_norm_limit hq h₂ (fun n => m (profiles n).1.continuous _) (m hF.continuous _) lim
  exact le_of_tendsto_of_tendsto left' (right.const_mul k) (Eventually.of_forall (fun n => bound (b n) (profiles n).1 ⟨(profiles n).2.selfProfile (profiles n).1⟩))

/-- The power bound on the normal derivative of a Poisson correction follows
on every smooth bounded conductor from its geometry and the supplied profile
for the actual datum. Harmonic approximation supplies the comparison tests. -/
theorem ConductorWallArea.poisson_normal_flux_estimate {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {F : E 5 → ℝ} (L : ClassicalDirichletProfile G F),
      ContDiff ℝ 2 F → HasCompactSupport F → (∀ x ∈ (closure G)ᶜ, x ∉ K → laplacian F x = 0) →
      (∫ x, |fderiv ℝ F x (A.normal x)-L.normalDerivative A ho hb x|^p ∂(A.measure : Measure (E 5)))^(1/p) ≤
        C*(∫ x in K ∩ (closure G)ᶜ, |laplacian F x|^p)^(1/p) := by
  obtain ⟨C,hC,h⟩ := A.poisson_source_pair_bound ho hb hn hK
  refine ⟨C,hC,?_⟩
  intro p hp F L hF hk hs
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith only [hp])
  have h₂ : q ≤ 2 := by rw [hpq.conjugate_eq,div_le_iff₀ hpq.sub_one_pos]; linarith only [hp]
  let g (x : E 5) := fderiv ℝ F x (A.normal x)-L.normalDerivative A ho hb x
  have hg : Continuous g := ((hF.continuous_fderiv (by decide)).clm_apply A.normal_continuous).sub (L.normalDerivative_spec A ho hb).1
  apply A.flux_norm_of_smooth_pair_bound hb hg hp hpq (mul_nonneg (zero_le_one.trans hC)
    (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))
  intro b hsm
  apply A.pair_bound_from_harmonic_tests ho hb hg (by linarith only [hpq.symm.sub_one_pos]) h₂ _ b (hsm.of_le (by simp))
  rintro ψ reg ⟨H⟩
  have hpair := h hpq H L hF hk hs (fun x _ => ⟨ψ,reg.contDiffAt.of_le (by simp),EventuallyEq.rfl⟩)
  convert hpair using 1
  ring

end Cowling
