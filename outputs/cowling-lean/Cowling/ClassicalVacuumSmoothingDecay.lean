module

public import Cowling.ClassicalVacuumMollification
public import Cowling.ClassicalVacuumWallEnergy
public import Cowling.ClassicalNewtonPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Classical ENNReal Convolution
namespace Cowling

/-- The energy and Sobolev norms of a variational Dirichlet extension are
bounded independently of the open set on which its Laplacian vanishes. -/
theorem vacuum_extension_uniform_norms (f : VacuumEnergyTest ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D u J}, VacuumEnergyExtension D f u J → ‖u‖ ≤ C ∧ ‖J‖ ≤ C := by
  obtain ⟨S,hS,sob⟩ := vacuum_test_sobolev
  let E₀ := ‖vacuumTestGradient f‖
  let C := 1+‖vacuumTestValue f‖+(1+2*S)*E₀
  have hE : 0 ≤ E₀ := norm_nonneg _
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro D u J h
  have ort := h.variations.2 _ h.variations.1
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at ort
  have JB : ‖J‖ ≤ E₀ := by
    by_cases hj : 0 < ‖J‖
    · apply le_of_mul_le_mul_left (a := ‖J‖) _ hj
      rw [←sq,←ort]; exact real_inner_le_norm ..
    · exact (le_of_not_gt hj).trans hE
  obtain ⟨φ,limU,limJ⟩ := h.approximation
  have diff := le_of_tendsto_of_tendsto limU.norm (limJ.norm.const_mul S) (Eventually.of_forall (fun k => sob (φ k)))
  have corr : ‖vacuumTestGradient f-J‖ ≤ 2*E₀ := (norm_sub_le ..).trans (by linarith only [JB])
  have val := norm_sub_le (vacuumTestValue f) (vacuumTestValue f-u)
  rw [sub_sub_cancel] at val
  dsimp only [C]
  constructor
  · nlinarith only [val,diff,mul_le_mul_of_nonneg_left corr hS.le,hE]
  · nlinarith only [JB,hE,norm_nonneg (vacuumTestValue f),mul_nonneg hS.le hE]

/-- For a fixed compact kernel, convolution maps a perturbation small in
the five-dimensional Sobolev exponent to a uniformly small function. -/
theorem vacuum_smooth_uniform_bound {κ : E 5 → ℝ} (hc : Continuous κ) (hk : HasCompactSupport κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VacuumPotential, ∀ x, |vacuumSmooth u κ x| ≤ C*‖u‖ := by
  let p := VacuumPotentialExponent
  let q := (1-p⁻¹)⁻¹
  let L := ContinuousLinearMap.mul ℝ ℝ
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' (Fact.out : 1 ≤ VacuumPotentialExponent)
  have hκ := hc.memLp_of_hasCompactSupport hk (μ := volume) (p := q)
  let A := ‖L‖*(eLpNorm κ q volume).toReal
  have hA : 0 ≤ A := mul_nonneg L.opNorm_nonneg ENNReal.toReal_nonneg
  refine ⟨A+1,by positivity,?_⟩
  intro u x
  have H := enorm_convolution_le (p := p) (q := q) L (Lp.memLp u).aestronglyMeasurable hκ.aestronglyMeasurable x
  have fin : ‖L‖ₑ*eLpNorm (u : E 5 → ℝ) p volume*eLpNorm κ q volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top enorm_ne_top (Lp.memLp u).eLpNorm_ne_top) hκ.eLpNorm_ne_top
  have h := ENNReal.toReal_mono fin H
  simp only [ENNReal.toReal_mul,toReal_enorm] at h
  change |vacuumSmooth u κ x| ≤ ‖L‖*‖u‖*(eLpNorm κ q volume).toReal at h
  dsimp only [A]
  nlinarith only [h,norm_nonneg u]

/-- Smoothing a variational potential gives a function tending to zero at
infinity. Compact lifts approximate the potential in its global power norm. -/
theorem VacuumEnergyExtension.smooth_at_infinity {D f u J} (h : VacuumEnergyExtension D f u J)
    {κ : E 5 → ℝ} (hc : Continuous κ) (hk : HasCompactSupport κ) :
    Tendsto (vacuumSmooth u κ) (comap (fun y : E 5 => ‖y‖) atTop) (𝓝 0) := by
  obtain ⟨C,hC,bound⟩ := vacuum_smooth_uniform_bound hc hk
  obtain ⟨φ,limU,_⟩ := h.approximation
  have lim := (tendsto_const_nhds (x := vacuumTestValue f)).sub limU
  rw [sub_sub_cancel] at lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk'⟩ := (Metric.tendsto_nhds.mp lim (ε/C) (div_pos hε hC)).exists
  let g := (f : E 5 → ℝ)-(φ k : E 5 → ℝ)
  let v := vacuumTestValue f-vacuumTestValue (φ k)
  have hv : (v : E 5 → ℝ) =ᵐ[volume] g := by
    filter_upwards [Lp.coeFn_sub (vacuumTestValue f) (vacuumTestValue (φ k)),vacuum_test_value_ae f,vacuum_test_value_ae (φ k)] with y hy hf hφ
    rw [hy,Pi.sub_apply,hf,hφ]; rfl
  have hdiff : C*‖u-v‖ < ε := by
    rw [mul_comm,←lt_div_iff₀ hC,←dist_eq_norm,dist_comm]; exact hk'
  have supp : HasCompactSupport (vacuumSmooth g κ) := HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (f.hasCompactSupport.sub (φ k).hasCompactSupport) hk
  obtain ⟨R,_,hR⟩ := supp.isBounded.exists_pos_norm_le
  apply eventually_comap.mpr
  filter_upwards [eventually_gt_atTop R] with s hs x hx
  have hz : vacuumSmooth g κ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hs.not_ge (hx ▸ hR x h))
  have hi (w : VacuumPotential) : Integrable (fun y => w y*κ (x-y)) := hk.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    ((Lp.memLp w).locallyIntegrable (Fact.out : 1 ≤ VacuumPotentialExponent)) hc x
  have he : vacuumSmooth (u-v : VacuumPotential) κ x = vacuumSmooth u κ x-vacuumSmooth g κ x := by
    change (∫ y, (u-v : VacuumPotential) y*κ (x-y)) = (∫ y, u y*κ (x-y))-(∫ y, g y*κ (x-y))
    rw [←integral_sub (hi u) ((hi v).congr (hv.mono (fun _ he => congrArg (·*_) he)))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v,hv] with y h₁ h₂
    rw [h₁,Pi.sub_apply,h₂,sub_mul]
  have H := bound (u-v) x
  rw [he,hz,sub_zero] at H
  simpa only [Real.dist_eq,sub_zero] using H.trans_lt hdiff

/-- A compact interior Dirichlet core allows smoothing on the entire
closed exterior. The resulting profile is classical for its own smooth
boundary values, including all components and the unbounded exterior. -/
theorem VacuumEnergyExtension.smooth_exterior_harmonic {G : Set (E 5)} (hb : Bornology.IsBounded G)
    {D f u J} (h : VacuumEnergyExtension D f u J) {κ : E 5 → ℝ} (hκ : ContDiff ℝ ∞ κ) (hk : HasCompactSupport κ)
    (hs : ∀ x ∈ (closure G)ᶜ, tsupport (fun y => κ (x-y)) ⊆ D) :
    VacuumHarmonicExtension (closure G)ᶜ (vacuumSmooth u κ) (vacuumSmooth u κ) := by
  have sm := vacuum_smooth_regular ((Lp.memLp u).locallyIntegrable (Fact.out : 1 ≤ VacuumPotentialExponent)) hκ hk
  refine ⟨sm.continuous.continuousOn,fun _ _ => sm.contDiffAt.of_le (by simp),
    fun x hx => h.smooth_harmonic hκ hk x (hs x hx),fun _ _ => rfl,?_⟩
  rw [bounded_conductor_vacuum_infinity hb]
  exact h.smooth_at_infinity hκ.continuous hk

/-- A smooth ambient field that solves the exterior equation supplies its own
classical Dirichlet profile, with its ambient derivatives on every wall. -/
def VacuumHarmonicExtension.selfProfile {G : Set (E 5)} {b : E 5 → ℝ}
    (h : VacuumHarmonicExtension (closure G)ᶜ b b) (reg : ContDiff ℝ ∞ b) : ClassicalDirichletProfile G b :=
  ⟨b,h,fun _ _ => ⟨b,reg.contDiffAt.of_le (by simp),EventuallyEq.rfl⟩⟩

end Cowling
