module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
This file proves elementary consequences of exponential upper bounds. These
results concern real profiles. They do not assume or prove a parabolic estimate.
The energy profiles to which they are applied are separately nonnegative.
-/

noncomputable section

namespace Cowling

/-- An exponential upper bound has a nonnegative prefactor and a positive rate. -/
def ExpUpperBoundFrom (f : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧
    ∀ t : ℝ, t₀ ≤ t → f t ≤ C * Real.exp (-σ * t)

/-- A uniform field bound uses pointwise norms, so no totalized supremum is used. -/
def UniformExpBoundFrom {X E : Type*} [NormedAddCommGroup E]
    (f : ℝ → X → E) (s : Set X) (t₀ : ℝ) : Prop :=
  ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧
    ∀ t : ℝ, t₀ ≤ t → ∀ x ∈ s, ‖f t x‖ ≤ C * Real.exp (-σ * t)

lemma exp_neg_mul_le_of_rate_le {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    Real.exp (-b * t) ≤ Real.exp (-a * t) := by
  apply Real.exp_le_exp.mpr
  nlinarith

lemma exp_neg_mul_le_of_time_le {σ s t : ℝ} (hσ : 0 ≤ σ) (hst : s ≤ t) :
    Real.exp (-σ * t) ≤ Real.exp (-σ * s) := by
  apply Real.exp_le_exp.mpr
  nlinarith

theorem ExpUpperBoundFrom.of_le {f g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ExpUpperBoundFrom g t₀) (hfg : ∀ t, t₀ ≤ t → f t ≤ g t) :
    ExpUpperBoundFrom f t₀ := by
  obtain ⟨C, σ, hC, hσ, hg⟩ := hg
  exact ⟨C, σ, hC, hσ, fun t ht => (hfg t ht).trans (hg t ht)⟩

theorem ExpUpperBoundFrom.add {f g : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : ExpUpperBoundFrom f t₀) (hg : ExpUpperBoundFrom g t₀) :
    ExpUpperBoundFrom (fun t => f t + g t) t₀ := by
  obtain ⟨Cf, σf, hCf, hσf, hf⟩ := hf
  obtain ⟨Cg, σg, hCg, hσg, hg⟩ := hg
  refine ⟨Cf + Cg, min σf σg, add_nonneg hCf hCg,
    lt_min hσf hσg, ?_⟩
  intro t ht
  have ht' : 0 ≤ t := ht₀.trans ht
  have ef := exp_neg_mul_le_of_rate_le (min_le_left σf σg) ht'
  have eg := exp_neg_mul_le_of_rate_le (min_le_right σf σg) ht'
  calc
    f t + g t ≤ Cf * Real.exp (-σf * t) + Cg * Real.exp (-σg * t) :=
      add_le_add (hf t ht) (hg t ht)
    _ ≤ Cf * Real.exp (-(min σf σg) * t) +
        Cg * Real.exp (-(min σf σg) * t) :=
      add_le_add (mul_le_mul_of_nonneg_left ef hCf)
        (mul_le_mul_of_nonneg_left eg hCg)
    _ = (Cf + Cg) * Real.exp (-(min σf σg) * t) := by ring

theorem ExpUpperBoundFrom.const_mul {f : ℝ → ℝ} {t₀ K : ℝ}
    (hf : ExpUpperBoundFrom f t₀) (hK : 0 ≤ K) :
    ExpUpperBoundFrom (fun t => K * f t) t₀ := by
  obtain ⟨C, σ, hC, hσ, hf⟩ := hf
  refine ⟨K * C, σ, mul_nonneg hK hC, hσ, ?_⟩
  intro t ht
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf t ht) hK

theorem ExpUpperBoundFrom.mul {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ExpUpperBoundFrom f t₀) (hg : ExpUpperBoundFrom g t₀)
    (_hf₀ : ∀ t, t₀ ≤ t → 0 ≤ f t) (hg₀ : ∀ t, t₀ ≤ t → 0 ≤ g t) :
    ExpUpperBoundFrom (fun t => f t * g t) t₀ := by
  obtain ⟨Cf, σf, hCf, hσf, hf⟩ := hf
  obtain ⟨Cg, σg, hCg, hσg, hg⟩ := hg
  refine ⟨Cf * Cg, σf + σg, mul_nonneg hCf hCg, add_pos hσf hσg, ?_⟩
  intro t ht
  calc
    f t * g t ≤ (Cf * Real.exp (-σf * t)) *
        (Cg * Real.exp (-σg * t)) :=
      mul_le_mul (hf t ht) (hg t ht) (hg₀ t ht)
        (mul_nonneg hCf (Real.exp_pos _).le)
    _ = (Cf * Cg) * Real.exp (-(σf + σg) * t) := by
      rw [show -(σf + σg) * t = -σf * t + -σg * t by ring, Real.exp_add]
      ring

theorem ExpUpperBoundFrom.square {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ExpUpperBoundFrom f t₀) (hf₀ : ∀ t, t₀ ≤ t → 0 ≤ f t) :
    ExpUpperBoundFrom (fun t => (f t) ^ 2) t₀ := by
  simpa only [pow_two] using hf.mul hf hf₀ hf₀

theorem expUpperBound_exp {C σ t₀ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    ExpUpperBoundFrom (fun t => C * Real.exp (-σ * t)) t₀ :=
  ⟨C, σ, hC, hσ, fun _ _ => le_rfl⟩

theorem ExpUpperBoundFrom.shift_one {f : ℝ → ℝ}
    (hf : ExpUpperBoundFrom f 0) :
    ExpUpperBoundFrom (fun t => f (t - 1)) 1 := by
  obtain ⟨C, σ, hC, hσ, hf⟩ := hf
  refine ⟨C * Real.exp σ, σ, mul_nonneg hC (Real.exp_pos _).le, hσ, ?_⟩
  intro t ht
  calc
    f (t - 1) ≤ C * Real.exp (-σ * (t - 1)) := hf _ (by linarith)
    _ = (C * Real.exp σ) * Real.exp (-σ * t) := by
      rw [show -σ * (t - 1) = σ + -σ * t by ring, Real.exp_add]
      ring

/-- A bound on the first unit interval extends an eventual decay bound to all nonnegative times. -/
theorem ExpUpperBoundFrom.extend_to_zero {f : ℝ → ℝ}
    (hf : ExpUpperBoundFrom f 1)
    (hshort : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ K) :
    ExpUpperBoundFrom f 0 := by
  obtain ⟨C, σ, hC, hσ, hf⟩ := hf
  obtain ⟨K, hK, hshort⟩ := hshort
  refine ⟨K * Real.exp σ + C, σ,
    add_nonneg (mul_nonneg hK (Real.exp_pos _).le) hC, hσ, ?_⟩
  intro t ht
  by_cases ht₁ : 1 ≤ t
  · exact (hf t ht₁).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hK (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · have ht₁' : t ≤ 1 := (lt_of_not_ge ht₁).le
    have he : 1 ≤ Real.exp σ * Real.exp (-σ * t) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    calc
      f t ≤ K := hshort t ⟨ht, ht₁'⟩
      _ ≤ K * (Real.exp σ * Real.exp (-σ * t)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hK
      _ ≤ (K * Real.exp σ + C) * Real.exp (-σ * t) := by
        have : 0 ≤ C * Real.exp (-σ * t) := mul_nonneg hC (Real.exp_pos _).le
        nlinarith

/-- Two uniform estimates can be expressed with one prefactor and one rate. -/
theorem uniformExpBounds_common_constants
    {X Y E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → X → E} {g : ℝ → Y → F} {s : Set X} {u : Set Y} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hf : UniformExpBoundFrom f s t₀)
    (hg : UniformExpBoundFrom g u t₀) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ t : ℝ, t₀ ≤ t →
      (∀ x ∈ s, ‖f t x‖ ≤ C * Real.exp (-σ * t)) ∧
      (∀ y ∈ u, ‖g t y‖ ≤ C * Real.exp (-σ * t)) := by
  obtain ⟨Cf, σf, hCf, hσf, hf⟩ := hf
  obtain ⟨Cg, σg, hCg, hσg, hg⟩ := hg
  refine ⟨Cf + Cg, min σf σg, add_nonneg hCf hCg, lt_min hσf hσg, ?_⟩
  intro t ht
  have ht' : 0 ≤ t := ht₀.trans ht
  constructor
  · intro x hx
    calc
      ‖f t x‖ ≤ Cf * Real.exp (-σf * t) := hf t ht x hx
      _ ≤ Cf * Real.exp (-(min σf σg) * t) :=
        mul_le_mul_of_nonneg_left
          (exp_neg_mul_le_of_rate_le (min_le_left σf σg) ht') hCf
      _ ≤ (Cf + Cg) * Real.exp (-(min σf σg) * t) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCg) (Real.exp_pos _).le
  · intro y hy
    calc
      ‖g t y‖ ≤ Cg * Real.exp (-σg * t) := hg t ht y hy
      _ ≤ Cg * Real.exp (-(min σf σg) * t) :=
        mul_le_mul_of_nonneg_left
          (exp_neg_mul_le_of_rate_le (min_le_right σf σg) ht') hCg
      _ ≤ (Cf + Cg) * Real.exp (-(min σf σg) * t) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf) (Real.exp_pos _).le

/-- This theorem checks the last scalar step of the energy smoothing argument.
The smoothing inequality itself is an explicit hypothesis and remains a PDE obligation. -/
theorem expUpperBound_of_window_smoothing {f g E : ℝ → ℝ} {K : ℝ}
    (hf : ExpUpperBoundFrom f 0) (hg : ExpUpperBoundFrom g 0) (hK : 0 ≤ K)
    (hsmooth : ∀ t : ℝ, 1 ≤ t → ∀ d n : ℝ, 0 ≤ d → 0 ≤ n →
      (∀ s ∈ Set.Icc (t - 1) t, f s ≤ d) →
      (∀ s ∈ Set.Icc (t - 1) t, g s ≤ n) → E t ≤ K * (d + n ^ 2)) :
    ExpUpperBoundFrom E 1 := by
  obtain ⟨Cf, σf, hCf, hσf, hf⟩ := hf
  obtain ⟨Cg, σg, hCg, hσg, hg⟩ := hg
  let F : ℝ → ℝ := fun t => Cf * Real.exp (-σf * (t - 1))
  let G : ℝ → ℝ := fun t => Cg * Real.exp (-σg * (t - 1))
  have hF : ExpUpperBoundFrom F 1 :=
    (expUpperBound_exp (t₀ := 0) hCf hσf).shift_one
  have hG : ExpUpperBoundFrom G 1 :=
    (expUpperBound_exp (t₀ := 0) hCg hσg).shift_one
  have hG₀ : ∀ t, 1 ≤ t → 0 ≤ G t := fun _ _ =>
    mul_nonneg hCg (Real.exp_pos _).le
  apply ExpUpperBoundFrom.of_le (((hF.add (by norm_num) (hG.square hG₀)).const_mul hK))
  intro t ht
  apply hsmooth t ht (F t) (G t)
  · exact mul_nonneg hCf (Real.exp_pos _).le
  · exact hG₀ t ht
  · intro s hs
    exact (hf s (by linarith [hs.1])).trans
      (mul_le_mul_of_nonneg_left
        (exp_neg_mul_le_of_time_le hσf.le hs.1) hCf)
  · intro s hs
    exact (hg s (by linarith [hs.1])).trans
      (mul_le_mul_of_nonneg_left
        (exp_neg_mul_le_of_time_le hσg.le hs.1) hCg)

end Cowling
