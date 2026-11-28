module

public import Cowling.WeakCirculationBalance
public import Cowling.WeakToroidalEnergyClosure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The time integral of the meridional forcing is bounded independently of
the final time and uniformly over the full coefficient class. -/
theorem solution_integrated_meridional_field {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J →
      Axisymmetric (B 0) → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        (∫ r in Ioc s t, ‖meridionalProjection (B r)‖) ≤ C*‖B 0‖ := by
  obtain ⟨P,σ,hP,hσ,h⟩ := weak_meridional_energy_decay_general geo ha hM hL
  let γ := σ/2
  have hγ : 0 < γ := half_pos hσ
  refine ⟨Real.sqrt P/γ,div_pos (Real.sqrt_pos.mpr hP) hγ,?_⟩
  intro c hc B J sol hs s t h₀ _
  let K := Real.sqrt P*‖B 0‖
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hp r (hr : 0 ≤ r) : ‖meridionalProjection (B r)‖ ≤ K*Real.exp (-γ*r) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)).mp
    have hrate : 2*(-γ*r) = -σ*r := by dsimp [γ]; ring
    rw [mul_pow,←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-γ*r) = -σ*r from hrate]
    dsimp [K]
    rw [mul_pow,Real.sq_sqrt hP.le,mul_right_comm]
    exact h hc sol hs r hr
  have hsub : Ioc s t ⊆ Ioi (0:ℝ) := fun _ hr => h₀.trans_lt hr.1
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0
  have him : IntegrableOn (fun r => ‖meridionalProjection (B r)‖) (Ioc s t) :=
    (((meridionalProjection.continuous.comp_continuousOn (sol.continuous.mono (fun _ h => h.1))).norm).integrableOn_compact
      (K := Icc (0:ℝ) t) isCompact_Icc).mono_set (fun _ hr => ⟨h₀.trans hr.1.le,hr.2⟩)
  have h₁ := integral_mono_ae him ((hi.mono_set hsub).const_mul K)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hp r (hsub hr).le))
  have h₂ := setIntegral_mono_set hi (ae_of_all _ (fun r => (Real.exp_pos (-γ*r)).le)) (ae_of_all _ hsub)
  rw [integral_const_mul] at h₁
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hγ)] at h₂
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq] at h₂
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hK).trans_eq (by dsimp [K]; ring))

/-- The unsigned mass of the physical circulation at graph times after the first
unit interval is uniformly bounded by the initial magnetic norm. -/
theorem solution_uniform_unsigned_circulation {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J →
      Axisymmetric (B 0) → ∀ t ≥ (1:ℝ), CurlGraph G (B t) (J t) → unsignedCirculation (B t) ≤ C*‖B 0‖ := by
  obtain ⟨V,hV,hinc⟩ := solution_unsigned_circulation_increment geo ha hM hL
  obtain ⟨P,hP,hforcing⟩ := solution_integrated_meridional_field geo ha hM hL
  obtain ⟨W,hW,hcur⟩ := unsigned_circulation_current_bound geo
  obtain ⟨_,K,_,hK,hstart⟩ := solution_initial_window geo ha hM hL
  refine ⟨W*Real.sqrt K+V*P,add_nonneg (mul_nonneg hW (Real.sqrt_nonneg _)) (mul_nonneg hV hP.le),?_⟩
  intro c hc B J sol hs t ht hg
  obtain ⟨s,hs',_,hgs,hj⟩ := (hstart hc sol).2.2 (fun _ => True) (ae_of_all _ (fun _ => trivial))
  have hjs : ‖J s‖ ≤ Real.sqrt K*‖B 0‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rwa [mul_pow,Real.sq_sqrt hK.le]
  have hst := hs'.2.le.trans ht
  have h₁ := (hcur hgs (solution_preserves_initial_symmetry geo ha hM hL hc sol hs hs'.1.le)).2
  have h₂ := hinc hc sol hs hs'.1.le hst hgs hg
  have h₃ := mul_le_mul_of_nonneg_left (hforcing hc sol hs hs'.1.le hst) hV
  linarith only [h₁.trans (mul_le_mul_of_nonneg_left hjs hW),h₂,h₃]

/-- Every finite-energy weak solution allowed by Theorem 2 has uniformly
bounded total magnetic energy on the entire half-line. The constant includes
the exterior and all cavities and depends only on geometry and coefficient bounds. -/
theorem weak_total_magnetic_energy_bounded {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J →
      Axisymmetric (B 0) → ∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ K*‖B 0‖^2 := by
  obtain ⟨C,hC,hm⟩ := solution_uniform_unsigned_circulation geo ha hM hL
  obtain ⟨K,σ,hK,hσ,_,h⟩ := weak_energy_of_unsigned_circulation geo ha hM hL (sq_nonneg C) (le_refl (0:ℝ))
  refine ⟨K,hK,?_⟩
  intro c hc B J sol hs t ht
  have hmass : ∀ᵐ r ∂volume.restrict (Ici (1:ℝ)), (unsignedCirculation (B r))^2 ≤
      C^2*‖B 0‖^2*Real.exp (-(0:ℝ)*(r-1)) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) (le_refl volume)) sol.graph,
      ae_restrict_mem measurableSet_Ici] with r hg hr
    have hz : 0 ≤ unsignedCirculation (B r) := integral_nonneg (fun _ => abs_nonneg _)
    simpa only [mul_pow,neg_zero,zero_mul,Real.exp_zero,mul_one] using
      (sq_le_sq₀ hz (mul_nonneg hC (norm_nonneg _))).mpr (hm hc sol hs r hr hg)
  have hdec := h hc sol hs hmass t ht
  have hsmall := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) ht)
  exact hdec.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hsmall) (sq_nonneg _))

end Cowling.Weak
