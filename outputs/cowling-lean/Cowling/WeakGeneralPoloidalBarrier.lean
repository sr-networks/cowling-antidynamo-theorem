module

public import Cowling.WeakGeneralMeridionalDecay
public import Cowling.WeakTimeRestart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- A pointwise bound on the recovered potential is closed under strong
convergence of the physical fields. It holds on the entire meridian. -/
theorem poloidal_bound_of_field_limit {b : ℕ → Field} {B : Field} (hb : Tendsto b atTop (𝓝 B))
    {u : ℕ → poloidalEnergySpace} {v : poloidalEnergySpace}
    (hu : ∀ n, cylindricalCurl (u n) = meridionalProjection (b n))
    (hv : cylindricalCurl v = meridionalProjection B) (sign : ℝ) (H : ℝ × ℝ → ℝ)
    (hbound : ∀ n, ∀ᵐ y ∂volume.restrict meridianHalf, sign*poloidalValue (u n).val y ≤ H y) :
    ∀ᵐ y ∂volume.restrict meridianHalf, sign*poloidalValue v.val y ≤ H y := by
  obtain ⟨P,_,hP,_⟩ := cylindrical_energy_potential_operator
  have he n : P (meridionalProjection (b n)) = u n := (hu n) ▸ hP (u n)
  have he' : P (meridionalProjection B) = v := hv ▸ hP v
  have h := ((P.continuous.comp meridionalProjection.continuous).tendsto B).comp hb
  have hu' : Tendsto u atTop (𝓝 v) := by simpa only [Function.comp_def,he,he'] using h
  have h₂ : Tendsto (fun n => (u n).val 2) atTop (𝓝 (v.val 2)) :=
    (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).tendsto v).comp hu'
  obtain ⟨k,_,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  filter_upwards [hlim,ae_all_iff.mpr (fun n => hbound (k n))] with y hy hh
  exact le_of_tendsto' ((hy.const_mul (Real.sqrt y.1)).const_mul sign) hh

/-- Any initial signed ordering of the poloidal potential in the conductor
propagates across every interface, including all cavities, at every later time.
All time-measurable coefficients in Theorem 2 are allowed. -/
theorem weak_poloidal_comparison_all_times {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ k c rate : ℝ, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      ∀ {d : Coefficients}, Admissible G d a M L → ∀ {B J}, Solution G d B J → Axisymmetric (B 0) →
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {u v : poloidalEnergySpace},
      cylindricalCurl u = meridionalProjection (B s) → cylindricalCurl v = meridionalProjection (B t) →
      ∀ (sign A : ℝ), 0 ≤ A →
      (∀ᵐ x ∂volume.restrict G, sign*poloidalValue u.val (radiusHeight x) ≤
        A*transmissionBarrier k c (radiusHeight x).1 (radiusHeight x).2) →
      ∀ᵐ y ∂volume.restrict meridianHalf, sign*poloidalValue v.val y ≤
        A*Real.exp (-rate*(t-s))*transmissionBarrier k c y.1 y.2 := by
  obtain ⟨k,c,rate,H,hk,hc,hr,hrep,hform,hlocal⟩ := transport_order_on_profile geo ha hM hL
  refine ⟨k,c,rate,hk,hc,hr,?_⟩
  have fromZero {d : Coefficients} (hd : Admissible G d a M L) {B J : ℝ → Field}
      (sol : Solution G d B J) (hsym : Axisymmetric (B 0)) {t : ℝ} (ht : 0 ≤ t)
      {u v : poloidalEnergySpace} (hu : cylindricalCurl u = meridionalProjection (B 0))
      (hv : cylindricalCurl v = meridionalProjection (B t)) (sign A : ℝ) (hA : 0 ≤ A)
      (hinit : ∀ᵐ x ∂volume.restrict G, sign*poloidalValue u.val (radiusHeight x) ≤
        A*transmissionBarrier k c (radiusHeight x).1 (radiusHeight x).2) :
      ∀ᵐ y ∂volume.restrict meridianHalf, sign*poloidalValue v.val y ≤ A*Real.exp (-rate*t)*transmissionBarrier k c y.1 y.2 := by
    obtain ⟨d',hd',hsep,hvel,hη⟩ := admissible_grid_diffusivity_approximation geo ha hM hL hd
    choose F K h₀ hsol using fun n => solution_change_coefficients geo ha hM hL (hd' n) sol
    have hsym' n : Axisymmetric (F n 0) := h₀ n ▸ hsym
    choose w hw hwcurl hloc using fun n => hlocal (hd' n) (hsol n) (hsym' n)
    have hconv : Tendsto (fun n => F n t) atTop (𝓝 (B t)) := by
      apply solution_field_tendsto_of_coefficients geo ha hM hL hd' hd _ hsol sol
        (tendsto_const_nhds.congr (fun n => (h₀ n).symm)) ht
      filter_upwards [hη] with r hηr
      filter_upwards [hηr] with x hx
      exact ⟨by simp only [hvel]; exact tendsto_const_nhds,hx⟩
    apply poloidal_bound_of_field_limit hconv (fun n => hwcurl n t ht) hv sign
    intro n
    have ho := poloidal_comparison_on_subintervals geo ha hM hL (hd' n) (hsol n) (hsym' n) (hw n) (hwcurl n)
      H hrep hform (fun l r => ∃ w : PoloidalDiffusionScale, w.FactorsOn G (d' n) a l r) (hsep n)
      (fun l r sign A hl hlr hA ⟨w,hw⟩ => hloc n l r sign A hl hlr hA w hw)
    obtain ⟨P,_,hP,_⟩ := cylindrical_energy_potential_operator
    have he : cylindricalCurl (w n 0) = cylindricalCurl u := (hwcurl n 0 le_rfl).trans ((h₀ n) ▸ hu.symm)
    have hw₀ : w n 0 = u := (hP _).symm.trans ((congrArg P he).trans (hP _))
    simpa only [sub_zero] using ho 0 sign A le_rfl hA (hw₀ ▸ hinit) t ht
  intro d hd B J sol hsym s t hs hst u v hu hv sign A hA hinit
  have hs' := solution_preserves_initial_symmetry geo ha hM hL hd sol hsym hs
  apply fromZero (admissible_after hd hs) (sol.after hs) (by simpa only [zero_add] using hs') (sub_nonneg.mpr hst)
    (by simpa only [zero_add] using hu) (by simpa only [sub_add_cancel] using hv) sign A hA hinit

end Cowling.Weak
