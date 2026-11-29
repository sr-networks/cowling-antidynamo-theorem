module

public import Cowling.ClassicalCavityOscillation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- The reference value on a ball is the ordinary planar average. -/
def cavityMean (B : Set (E 2)) (φ : E 2 → ℝ) : ℝ := (∫ x in B, φ x)/volume.real B

/-- This integral measures the deviation from a chosen scalar value on the indicated set. -/
def cavityOsc (A : Set (E 2)) (φ : E 2 → ℝ) (c : ℝ) : ℝ := ∫ x in A, |φ x-c|

def cavityGradientMass (D : Set (E 2)) (φ : E 2 → ℝ) : ℝ := ∫ x in D, ‖gradient φ x‖

theorem cavity_continuous_integrable {A : Set (E 2)} (hb : Bornology.IsBounded A)
    {X : Type*} [NormedAddCommGroup X] {f : E 2 → X} (hf : Continuous f) : IntegrableOn f A :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem cavity_pair_integrable {A B : Set (E 2)} (ha : Bornology.IsBounded A) (hb : Bornology.IsBounded B)
    {φ : E 2 → ℝ} (hc : Continuous φ) :
    IntegrableOn (fun x => ∫ y in B, |φ x-φ y|) A := by
  have h : Integrable (fun p : E 2 × E 2 => |φ p.1-φ p.2|) ((volume.restrict A).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs.continuousOn.integrableOn_compact
      (μ := volume.prod volume) (ha.isCompact_closure.prod hb.isCompact_closure)).mono_set (prod_mono subset_closure subset_closure)
  exact h.integral_prod_left

theorem cavity_pair_oscillation {D A B : Set (E 2)} (hbd : Bornology.IsBounded D)
    (hD : MeasurableSet D) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : A ⊆ D) (hb : B ⊆ D) (hvis : ∀ x ∈ A, ∀ y ∈ B, segment ℝ x y ⊆ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : E 2 → ℝ, ContDiff ℝ 1 φ →
      (∫ x in A, ∫ y in B, |φ x-φ y|) ≤ K*cavityGradientMass D φ := by
  obtain ⟨S,hS,hxS⟩ := hbd.exists_pos_norm_le
  let R := 2*S+1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R*volume.real (ball (0 : E 2) R),mul_nonneg hR.le measureReal_nonneg,?_⟩
  intro φ hf
  have h := cavity_pair_oscillation_lintegral hD hA hB hR (fun x hx y hy =>
    ⟨hvis x hx y hy,by
      have H := dist_triangle y 0 x
      rw [dist_zero_right,dist_zero_left] at H
      dsimp [R]; linarith only [H,hxS y (hb hy),hxS x (ha hx)]⟩) hf
  have hi x : IntegrableOn (fun y => |φ x-φ y|) B :=
    cavity_continuous_integrable (hbd.subset hb) (continuous_const.sub hf.continuous).abs
  have hpair := cavity_pair_integrable (hbd.subset ha) (hbd.subset hb) hf.continuous
  have hmass : ENNReal.ofReal (cavityGradientMass D φ) = ∫⁻ x in D, ENNReal.ofReal ‖gradient φ x‖ :=
    ofReal_integral_eq_lintegral_ofReal (cavity_continuous_integrable hbd (cartesian_gradient_continuous hf).norm)
      (ae_of_all _ (fun x => norm_nonneg _))
  have he : ENNReal.ofReal (∫ x in A, ∫ y in B, |φ x-φ y|) = ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal |φ x-φ y| := by
    rw [ofReal_integral_eq_lintegral_ofReal hpair (ae_of_all _ (fun _ => integral_nonneg (fun _ => abs_nonneg _)))]
    apply lintegral_congr
    intro x
    exact ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ (fun _ => abs_nonneg _))
  have hfinite : volume (ball (0 : E 2) R) ≠ ⊤ := measure_ball_lt_top.ne
  have hv : ENNReal.ofReal (volume.real (ball (0 : E 2) R)) = volume (ball (0 : E 2) R) := ENNReal.ofReal_toReal hfinite
  have hg : 0 ≤ cavityGradientMass D φ := integral_nonneg (fun _ => norm_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hR.le measureReal_nonneg) hg)).mp
  rw [he,ENNReal.ofReal_mul (mul_nonneg hR.le measureReal_nonneg),ENNReal.ofReal_mul hR.le,hv,hmass]
  exact h.trans_eq (by ac_rfl)

/-- On a visible interior ball the average controls the oscillation through
the integral of the gradient on the entire cavity. -/
theorem cavity_anchor_oscillation {D B : Set (E 2)} (hbd : Bornology.IsBounded D) (hD : MeasurableSet D)
    (hB : MeasurableSet B) (hb : B ⊆ D) (hv : 0 < volume.real B)
    (hvis : ∀ x ∈ B, ∀ y ∈ B, segment ℝ x y ⊆ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : E 2 → ℝ, ContDiff ℝ 1 φ →
      cavityOsc B φ (cavityMean B φ) ≤ C*cavityGradientMass D φ := by
  obtain ⟨K,hK,hpair⟩ := cavity_pair_oscillation hbd hD hB hB hb hb hvis
  refine ⟨K/volume.real B,div_nonneg hK hv.le,?_⟩
  intro φ hf
  have hi := cavity_continuous_integrable (hbd.subset hb) hf.continuous
  have hconst (a : ℝ) : IntegrableOn (fun _ : E 2 => a) B :=
    cavity_continuous_integrable (hbd.subset hb) continuous_const
  have hp (x : E 2) : volume.real B*|φ x-cavityMean B φ| ≤ ∫ y in B, |φ x-φ y| := by
    have he : volume.real B*(φ x-cavityMean B φ) = ∫ y in B, φ x-φ y := by
      rw [integral_sub (hconst _) hi,setIntegral_const,smul_eq_mul,cavityMean]
      field_simp
    rw [←abs_of_nonneg hv.le,←abs_mul,he]
    exact abs_integral_le_integral_abs
  have hInt : IntegrableOn (fun x => volume.real B*|φ x-cavityMean B φ|) B :=
    cavity_continuous_integrable (hbd.subset hb) ((hf.continuous.sub continuous_const).abs.const_mul (volume.real B))
  have h := (integral_mono hInt (cavity_pair_integrable (hbd.subset hb) (hbd.subset hb) hf.continuous) hp).trans (hpair φ hf)
  rw [integral_const_mul] at h
  change _ ≤ (K/volume.real B)*_
  rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm]
  exact h

/-- Oscillation control on an interior ball transfers to any patch visible
from that ball. The reference value can be chosen independently of both sets. -/
theorem cavity_transfer_oscillation {D A B : Set (E 2)} (hbd : Bornology.IsBounded D) (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : A ⊆ D) (hb : B ⊆ D) (hv : 0 < volume.real B)
    (hvis : ∀ x ∈ A, ∀ y ∈ B, segment ℝ x y ⊆ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : E 2 → ℝ), ContDiff ℝ 1 φ → ∀ c : ℝ,
      cavityOsc A φ c ≤ (K*cavityGradientMass D φ + volume.real A*cavityOsc B φ c)/volume.real B := by
  obtain ⟨K,hK,hpair⟩ := cavity_pair_oscillation hbd hD hA hB ha hb hvis
  refine ⟨K,hK,?_⟩
  intro φ hf c
  have hiA := hbd.subset ha
  have hiB := hbd.subset hb
  have H := cavity_pair_integrable hiA hiB hf.continuous
  have Hc : IntegrableOn (fun _ : E 2 => cavityOsc B φ c) A := cavity_continuous_integrable hiA continuous_const
  have hp (x : E 2) : volume.real B*|φ x-c| ≤ (∫ y in B, |φ x-φ y|)+cavityOsc B φ c := by
    calc
      _ = ∫ _ in B, |φ x-c| := (setIntegral_const _).symm
      _ ≤ ∫ y in B, |φ x-φ y|+|φ y-c| := integral_mono (cavity_continuous_integrable hiB continuous_const)
        (cavity_continuous_integrable hiB ((continuous_const.sub hf.continuous).abs.add (hf.continuous.sub continuous_const).abs))
        (fun y => abs_sub_le ..)
      _ = _ := integral_add (cavity_continuous_integrable hiB (continuous_const.sub hf.continuous).abs)
        (cavity_continuous_integrable hiB (hf.continuous.sub continuous_const).abs)
  have h := integral_mono (cavity_continuous_integrable hiA ((hf.continuous.sub continuous_const).abs.const_mul (volume.real B)))
    (H.add Hc) hp
  change (∫ x in A, volume.real B*|φ x-c|) ≤ ∫ x in A, (∫ y in B, |φ x-φ y|)+cavityOsc B φ c at h
  rw [integral_const_mul,integral_add H Hc,setIntegral_const,smul_eq_mul] at h
  rw [le_div_iff₀ hv,mul_comm]
  exact h.trans (add_le_add (hpair φ hf) le_rfl)

end Cowling
