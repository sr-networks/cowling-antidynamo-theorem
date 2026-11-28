module
public import Cowling.WeakComponentEnergy

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Both component energies are absolutely continuous. Their derivatives
are the powers in Faraday's law for the complementary projected currents. -/
theorem solution_component_energy_derivatives {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J} (sol : Solution G c B J) (hr : Axisymmetric (B 0)) {t : ℝ} (ht : 0 ≤ t) :
    let law (P Q : Field →L[ℝ] Field) :=
      let E := fun r => ‖P (B r)‖^2/2
      AbsolutelyContinuousOnInterval E 0 t ∧
      ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv E r = emfPair G c B J (Q (J r)) r
    law meridionalProjection azimuthalProjection ∧ law azimuthalProjection meridionalProjection := by
  have h z (hz : 0 ≤ z) := solution_component_energy_identities geo ha hM hL hc sol hr (s := 0) le_rfl hz
  have get (P Q : Field →L[ℝ] Field) (h₁ : IntegrableOn (fun r => emfPair G c B J (Q (J r)) r) (Ioc 0 t))
      (h₂ : ∀ z ∈ Icc 0 t, ‖P (B z)‖^2/2-‖P (B 0)‖^2/2 = ∫ r in Ioc 0 z, emfPair G c B J (Q (J r)) r) :=
    faraday_observation_ac (v := fun r => ‖P (B r)‖^2/2) ht h₁ h₂
  obtain ⟨hm,hd⟩ := get _ _ (h t ht).1.1 (fun z hz => (h z hz.1).1.2)
  obtain ⟨hb,hk⟩ := get _ _ (h t ht).2.1 (fun z hz => (h z hz.1).2.2)
  rw [restrict_Ioc_eq_restrict_Icc] at hd hk
  exact ⟨⟨hm,hd.mono (fun _ h => h.deriv)⟩,⟨hb,hk.mono (fun _ h => h.deriv)⟩⟩

/-- A small meridional velocity suffices for exponential decay of the total
magnetic energy of every finite-energy weak solution with axisymmetric initial
field. Diffusivity retains its full spatial and measurable time dependence.
The differential rotation can be arbitrarily large within its prescribed bound.
The decay rate and the meridional velocity threshold depend only on geometry
and the lower diffusivity bound. -/
theorem weak_energy_decay_small_meridional_flow {G : Set (E 3)} (geo : Geometry G) {a : ℝ} (ha : 0 < a) :
    ∃ U σ : ℝ, 0 < U ∧ 0 < σ ∧ ∀ {M L : ℝ}, a ≤ M → 0 ≤ L →
      ∃ K : ℝ, 0 < K ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      (∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
        ‖(withoutAngularVelocity c).velocity r x‖ ≤ U) →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) →
        ∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨C,hC,hmax⟩ := geometry_component_maxwell geo
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let U := a/(4*C)
  let σ := a/(2*C^2)
  have hU : 0 < U := by dsimp [U]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hUC : U*C = a/4 := by dsimp [U]; field_simp
  have hσC : σ*C^2 = a/2 := by dsimp [σ]; field_simp
  refine ⟨U,σ,hU,hσ,?_⟩
  intro M L hM hL
  obtain ⟨V,hV,hpower⟩ := solution_component_power_bounds geo ha hM hL
  let F := V^2/a
  let K := 1+2*F/σ
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith only [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hF) hσ.le]
  have habsorb : 2*F ≤ K*σ := by dsimp [K]; field_simp; linarith
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  intro c hc hu B J sol hrot t ht
  let P := fun r => ‖meridionalProjection (B r)‖^2/2
  let T := fun r => ‖azimuthalProjection (B r)‖^2/2
  let D := fun r => K*P r+T r
  obtain ⟨⟨hp,hp'⟩,⟨hb,hb'⟩⟩ := solution_component_energy_derivatives geo ha hM hL hc sol hrot ht
  change AbsolutelyContinuousOnInterval P 0 t at hp
  change AbsolutelyContinuousOnInterval T 0 t at hb
  have hd : AbsolutelyContinuousOnInterval D 0 t := (hp.const_mul K).add hb
  have hdif {f : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f 0 t) :
      ∀ᵐ r ∂volume.restrict (Icc 0 t), DifferentiableAt ℝ f r :=
    (ae_restrict_iff' measurableSet_Icc).mpr (by simpa [uIcc_of_le ht] using h.ae_differentiableAt)
  have hμ := Measure.restrict_mono (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ hx => hx.1) (le_refl volume)
  have hsign : ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv D r+σ*D r ≤ 0 := by
    filter_upwards [hp',hb',hdif hp,hdif hb,ae_mono hμ (hpower hc sol hrot),ae_mono hμ hu,
      ae_mono hμ sol.graph,ae_restrict_mem measurableSet_Icc] with r h₁ h₂ hdp hdt hw hv hg hr
    let m := ‖meridionalProjection (B r)‖
    let b := ‖azimuthalProjection (B r)‖
    let k := ‖azimuthalProjection (J r)‖
    let l := ‖meridionalProjection (J r)‖
    have hm₀ : 0 ≤ m := norm_nonneg _
    have hb₀ : 0 ≤ b := norm_nonneg _
    have hk₀ : 0 ≤ k := norm_nonneg _
    have hl₀ : 0 ≤ l := norm_nonneg _
    have hg' := hmax hg (solution_preserves_initial_symmetry geo ha hM hL hc sol hrot hr.1)
    have hm : m ≤ C*k := hg'.1
    have hbt : b ≤ C*l := hg'.2
    obtain ⟨hw₁,hw₂⟩ := hw U hU.le hv
    change deriv P r = _ at h₁; change deriv T r = _ at h₂
    change _ ≤ U*m*k-a*k^2 at hw₁
    change _ ≤ (U*b+V*m)*l-a*l^2 at hw₂
    have hs₁ : U*m*k ≤ a/4*k^2 := by
      calc
        _ ≤ U*(C*k)*k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hU.le) hk₀
        _ = _ := by rw [←mul_assoc,hUC]; ring
    have hs₂ : U*b*l ≤ a/4*l^2 := by
      calc
        _ ≤ U*(C*l)*l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbt hU.le) hl₀
        _ = _ := by rw [←mul_assoc,hUC]; ring
    have hy : V*m*l ≤ a/4*l^2+F*m^2 := by
      dsimp [F]; field_simp; nlinarith only [sq_nonneg (a*l-2*V*m)]
    have hrate (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : x ≤ C*y) : σ*x^2 ≤ a/2*y^2 := by
      have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx (mul_nonneg hCp.le hy)).mpr hh) hσ.le
      rwa [mul_pow,←mul_assoc,hσC] at h
    have hP : deriv P r + σ*m^2 ≤ 0 := by
      nlinarith only [h₁,hw₁,hs₁,hrate m k hm₀ hk₀ hm,mul_nonneg ha.le (sq_nonneg k)]
    have hT : deriv T r + σ*b^2 ≤ F*m^2 := by
      nlinarith only [h₂,hw₂,hs₂,hy,hrate b l hb₀ hl₀ hbt]
    have hd' : deriv D r = K*deriv P r+deriv T r :=
      ((hdp.hasDerivAt.const_mul K).add hdt.hasDerivAt).deriv
    rw [hd']; change _+σ*(K*(m^2/2)+b^2/2) ≤ 0
    have hbudget : F*m^2 ≤ (K*σ)*m^2/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right habsorb (sq_nonneg m)]
    nlinarith only [mul_le_mul_of_nonneg_left hP (zero_le_one.trans hK),hT,hbudget,
      mul_nonneg hσ.le (sq_nonneg b)]
  have hbound := ac_forced_energy_bound (s := 0) (t := t) (D := D) (κ := σ) (r := σ) (γ := σ)
    (A := 0) ht hd le_rfl le_rfl (le_refl (D 0)) (by simp) (by simpa using hsign)
  have hs r : 2*(P r+T r) = ‖B r‖^2 := by
    dsimp [P,T]; linarith only [physical_component_energy_split (B r)]
  have hlo r : P r+T r ≤ D r := by
    have hp₀ : 0 ≤ P r := by dsimp [P]; positivity
    dsimp [D]; linarith only [mul_le_mul_of_nonneg_right hK hp₀]
  have hhi r : D r ≤ K*(P r+T r) := by
    have ht₀ : 0 ≤ T r := by dsimp [T]; positivity
    dsimp [D]; nlinarith only [mul_le_mul_of_nonneg_right hK ht₀]
  rw [sub_zero] at hbound
  rw [←hs t,←hs 0]
  nlinarith only [hlo t,hbound,mul_le_mul_of_nonneg_right (hhi 0) (Real.exp_pos (-σ*t)).le]

end Cowling.Weak
