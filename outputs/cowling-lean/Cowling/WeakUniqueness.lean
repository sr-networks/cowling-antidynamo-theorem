module

public import Cowling.WeakUnaveragedFaraday

@[expose] public section

/-! The exact weak energy identity and the uniform Gårding estimate give uniqueness
in the finite-energy class. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

theorem conductorEmf_sub {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L) (B J F K : ℝ → Field) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), conductorEmf G c (B-F) (J-K) r =
      conductorEmf G c B J r-conductorEmf G c F K r := by
  filter_upwards [conductorEmf_ae geo hη hL hc (B-F) (J-K),conductorEmf_ae geo hη hL hc B J,conductorEmf_ae geo hη hL hc F K] with r hd hb hf
  apply Lp.ext
  filter_upwards [hd,hb,hf,Lp.coeFn_sub (B r) (F r),Lp.coeFn_sub (J r) (K r),
    Lp.coeFn_sub (conductorEmf G c B J r) (conductorEmf G c F K r)] with x h h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.sub_apply,h,h₁,h₂]; by_cases hg : x ∈ G
  · simp only [conductorEmfFun,indicator_of_mem hg,Pi.sub_apply,h₃,h₄,smul_sub]
    ext i; fin_cases i <;> simp [cross3] <;> ring
  · simp [conductorEmfFun,hg]

theorem solution_sub {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J F K : ℝ → Field} (u : Solution G c B J) (v : Solution G c F K) : Solution G c (B-F) (J-K) := by
  refine ⟨u.continuous.sub v.continuous,fun t ht => (u.currentL2 t ht).sub (v.currentL2 t ht),?_,?_⟩
  · filter_upwards [u.graph,v.graph] with r hu hv
    exact (curlGraphSubmodule G).sub_mem (x := (B r,J r)) (y := (F r,K r)) hu hv
  · intro p q hp s t hs hst
    have hx : emfPair G c (B-F) (J-K) q =ᵐ[volume.restrict (Ici (0:ℝ))] emfPair G c B J q-emfPair G c F K q := by
      filter_upwards [conductorEmf_sub geo hη hL hc B J F K,conductorEmf_pair geo hη hL hc (B-F) (J-K),
        conductorEmf_pair geo hη hL hc B J,conductorEmf_pair geo hη hL hc F K] with r h h₁ h₂ h₃
      simp only [Pi.sub_apply,←h₁,←h₂,←h₃,h,inner_sub_right]
    have hi : Ioc s t ⊆ Ici 0 := fun _ h => hs.trans h.1.le
    have hx' := (ae_mono (Measure.restrict_mono hi (le_refl volume))) hx
    obtain ⟨hU,h₁⟩ := u.faraday p q hp s t hs hst
    obtain ⟨hV,h₂⟩ := v.faraday p q hp s t hs hst
    refine ⟨(hU.sub hV).congr (Filter.EventuallyEq.symm hx'),?_⟩
    rw [integral_congr_ae hx']; simp only [Pi.sub_apply]
    rw [integral_sub hU hV]
    simp only [inner_sub_left]; linarith only [h₁,h₂]

/-- A solution with zero initial field remains zero on the entire physical time domain. -/
theorem solution_zero_initial {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (h₀ : B 0 = 0) {t : ℝ} (ht : 0 ≤ t) : B t = 0 := by
  obtain ⟨M,_,hm⟩ := uniform_faraday_garding geo hη hL
  let E := fun r => ‖B r‖^2/2
  let P := fun r => emfPair G c B J (J r) r
  have htime := solution_magnetic_energy_identity geo hη hη₁ hL hc sol (s := 0) le_rfl ht
  obtain ⟨hac,hd⟩ := faraday_observation_ac (v := E) (f := P) ht htime.1 (fun r hr =>
    (solution_magnetic_energy_identity geo hη hη₁ hL hc sol le_rfl hr.1).2)
  have hsign : ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv E r+(-2*M)*E r ≤ 0 := by
    rw [←restrict_Ioc_eq_restrict_Icc]
    have hsub : Ioc 0 t ⊆ Ici (0:ℝ) := fun _ h => h.1.le
    have hpow : ∀ᵐ r ∂volume.restrict (Ioc 0 t), P r ≤ M*‖B r‖^2-η₀/2*‖J r‖^2 :=
      ae_mono (Measure.restrict_mono hsub (le_refl volume)) (hm c hc B J sol)
    filter_upwards [hd,hpow] with r h hr
    rw [h.deriv]; dsimp [E]; nlinarith only [hr,mul_nonneg hη.le (sq_nonneg ‖J r‖)]
  have hf := ac_damped_comparison (H := fun _ => (0:ℝ)) (κ := -2*M) ht hac
    ((LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
    (by simp [E,h₀]) (hsign.mono (fun _ h => by simpa using h))
  have hz : ‖B t‖ = 0 := by change ‖B t‖^2/2 ≤ 0 at hf; nlinarith only [hf,norm_nonneg (B t),sq_nonneg ‖B t‖]
  exact norm_eq_zero.mp hz

/-- Two finite-energy solutions with the same initial magnetic field agree at every
nonnegative time, and their currents agree almost everywhere in time. -/
theorem solution_unique {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J F K : ℝ → Field} (u : Solution G c B J) (v : Solution G c F K) (hinit : B 0 = F 0) :
    EqOn B F (Ici 0) ∧ J =ᵐ[volume.restrict (Ici (0:ℝ))] K := by
  have h0 : (B-F) 0 = 0 := by simp [hinit]
  have hb : EqOn B F (Ici 0) := fun _ ht =>
    sub_eq_zero.mp (solution_zero_initial geo hη hη₁ hL hc (solution_sub geo hη hL hc u v) h0 ht)
  refine ⟨hb,?_⟩
  filter_upwards [u.graph,v.graph,ae_restrict_mem measurableSet_Ici] with r hr hs ht
  rw [←hb ht] at hs
  exact curlGraph_current_unique hr hs

end Cowling.Weak
