module

public import Cowling.WeakMeridionalFlowDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Grönwall's inequality with an integrable scalar growth rate applies to the
original absolutely continuous energy at every endpoint. -/
theorem energy_bound_integrable_rate {E g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : AbsolutelyContinuousOnInterval E 0 t) (hi : IntegrableOn g (Ioc 0 t))
    (hd : ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv E r ≤ g r*E r) :
    E t ≤ Real.exp (∫ r in Ioc 0 t, g r)*E 0 := by
  let S := fun z : ℝ => ∫ r in Ioc 0 z, g r
  obtain ⟨hS,hdS⟩ := faraday_observation_ac (v := S) ht hi (by intro r _; simp [S])
  let W := fun z => Real.exp (-S z)
  have he : ContDiff ℝ 1 Real.exp := Real.contDiff_exp
  let U := (fun z => -S z) '' uIcc 0 t
  have hU : IsCompact U := isCompact_uIcc.image_of_continuousOn hS.continuousOn.neg
  obtain ⟨_,hlip⟩ := he.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hU
  have hW : AbsolutelyContinuousOnInterval W 0 t := hlip.comp_absolutelyContinuousOnInterval (fun _ h => mem_image_of_mem _ h) hS.neg
  let Y := fun z => W z*E z
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => E 0) 0 t :=
    (LipschitzWith.const (E 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have heq : Y t ≤ E 0 := by
    apply ac_damped_comparison (D := Y) (H := fun _ => E 0) (κ := 0) ht (hW.mul hc) hconst (by simp [Y,W,S])
    rw [restrict_Ioc_eq_restrict_Icc] at hdS
    have hEd : ∀ᵐ r ∂volume.restrict (Icc 0 t), DifferentiableAt ℝ E r :=
      (ae_restrict_iff' measurableSet_Icc).mpr (by simpa [uIcc_of_le ht] using hc.ae_differentiableAt)
    filter_upwards [hdS,hd,hEd] with r hs h hr
    have hh := (hs.neg.exp.mul hr.hasDerivAt).deriv
    change deriv Y r = Real.exp (-S r)*(-g r)*E r+W r*deriv E r at hh
    simp only [hh,zero_mul,add_zero,deriv_const']
    dsimp [W]; nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-S r)).le]
  calc
    E t = Real.exp (S t)*Y t := by dsimp [Y,W]; rw [←mul_assoc,←Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left heq (Real.exp_pos _).le

/-- Meridional transport enters the global energy estimate through the integral
of its squared speed bound. Differential rotation changes the prefactor.
The integral may include intervals with arbitrarily large meridional speed
within the specified admissible coefficient bounds. -/
theorem weak_energy_bound_integrated_speed {G : Set (E 3)} (geo : Geometry G) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < a → ∀ {M L : ℝ}, a ≤ M → 0 ≤ L →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : Coefficients}, Admissible G c a M L → ∀ U : ℝ → ℝ,
      (∀ t ≥ (0:ℝ), IntegrableOn (fun r => U r^2) (Ioc 0 t)) →
      (∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), 0 ≤ U r ∧
        ∀ᵐ x ∂volume.restrict G, ‖(withoutAngularVelocity c).velocity r x‖ ≤ U r) →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ t ≥ (0:ℝ),
        ‖B t‖^2 ≤ K*Real.exp ((∫ r in Ioc 0 t, U r^2)/a-(a-δ)/C^2*t)*‖B 0‖^2 := by
  obtain ⟨C,hC,hmax⟩ := geometry_component_maxwell geo
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro δ hδ hδa M L hM hL
  obtain ⟨V,_,hpow⟩ := solution_component_power_bounds geo ha hM hL
  let K := 1+C^2*V^2/δ^2
  have hK : 1 ≤ K := by dsimp [K]; linarith only [div_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg V)) (sq_nonneg δ)]
  have hK₀ := zero_lt_one.trans_le hK
  have hbudget : V^2/(2*δ) ≤ K*δ/(2*C^2) := by
    dsimp [K]; field_simp; nlinarith only [sq_nonneg δ]
  refine ⟨K,hK,?_⟩
  intro c hc U hiU hU B J sol hsym t ht
  let P := fun r => ‖meridionalProjection (B r)‖^2/2
  let T := fun r => ‖azimuthalProjection (B r)‖^2/2
  let Y := fun r => K*P r+T r
  let σ := (a-δ)/C^2
  let g := fun r => U r^2/a-σ
  obtain ⟨⟨hp,hp'⟩,⟨hb,hb'⟩⟩ := solution_component_energy_derivatives geo ha hM hL hc sol hsym ht
  change AbsolutelyContinuousOnInterval P 0 t at hp
  change AbsolutelyContinuousOnInterval T 0 t at hb
  have hY : AbsolutelyContinuousOnInterval Y 0 t := (hp.const_mul K).add hb
  have hI : IntegrableOn g (Ioc 0 t) := ((hiU t ht).div_const a).sub (integrable_const σ)
  have hIeq : (∫ r in Ioc 0 t, g r) = (∫ r in Ioc 0 t, U r^2)/a-σ*t := by
    rw [show (∫ r in Ioc 0 t, g r) = _ from integral_sub ((hiU t ht).div_const a) (integrable_const σ),integral_div]
    simp [measureReal_def,Real.volume_Ioc,ht,mul_comm]
  have hdif {f : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f 0 t) :
      ∀ᵐ r ∂volume.restrict (Icc 0 t), DifferentiableAt ℝ f r :=
    (ae_restrict_iff' measurableSet_Icc).mpr (by simpa [uIcc_of_le ht] using h.ae_differentiableAt)
  have hμ := Measure.restrict_mono (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1) (le_refl volume)
  have hsign : ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv Y r ≤ g r*Y r := by
    filter_upwards [hp',hb',hdif hp,hdif hb,ae_mono hμ sol.graph,ae_mono hμ (hpow hc sol hsym),ae_mono hμ hU,
      ae_restrict_mem measurableSet_Icc] with r h₁ h₂ hdp hdt hg hw hvel hr
    let m := ‖meridionalProjection (B r)‖
    let b := ‖azimuthalProjection (B r)‖
    let k := ‖azimuthalProjection (J r)‖
    let l := ‖meridionalProjection (J r)‖
    obtain ⟨hm,hb₀⟩ := hmax hg (solution_preserves_initial_symmetry geo ha hM hL hc sol hsym hr.1)
    obtain ⟨hw₁,hw₂⟩ := hw (U r) hvel.1 hvel.2
    have hm' : m^2/C^2 ≤ k^2 := (div_le_iff₀ (sq_pos_of_pos hCp)).mpr (by
      simpa only [mul_pow,mul_comm (C^2)] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hm)
    have hb' : b^2/C^2 ≤ l^2 := (div_le_iff₀ (sq_pos_of_pos hCp)).mpr (by
      simpa only [mul_pow,mul_comm (C^2)] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb₀)
    have hy (x y v h : ℝ) (hh : 0 < h) : v*x*y ≤ v^2/(2*h)*x^2+h/2*y^2 := by
      field_simp; nlinarith only [sq_nonneg (v*x-h*y)]
    change deriv P r = _ at h₁; change deriv T r = _ at h₂
    rw [←h₁] at hw₁; rw [←h₂] at hw₂
    change deriv P r ≤ U r*m*k-a*k^2 at hw₁
    change deriv T r ≤ (U r*b+V*m)*l-a*l^2 at hw₂
    have hp₁ : deriv P r ≤ U r^2/(2*a)*m^2 - a/2*(m^2/C^2) := by
      linarith only [hw₁,hy m k (U r) a ha,mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ a/2)]
    have ht₁ : deriv T r ≤ U r^2/(2*a)*b^2+V^2/(2*δ)*m^2-(a-δ)/2*(b^2/C^2) := by
      nlinarith only [hw₂,hy b l (U r) a ha,hy m l V δ hδ,
        mul_le_mul_of_nonneg_left hb' (div_nonneg (sub_nonneg.mpr hδa.le) (by norm_num : (0:ℝ) ≤ 2))]
    rw [show deriv Y r = _ from ((hdp.hasDerivAt.const_mul K).add hdt.hasDerivAt).deriv]
    change _ ≤ (U r^2/a-(a-δ)/C^2)*(K*(m^2/2)+b^2/2)
    calc
      _ ≤ K*(U r^2/(2*a)*m^2-a/2*(m^2/C^2)) +
          (U r^2/(2*a)*b^2+V^2/(2*δ)*m^2-(a-δ)/2*(b^2/C^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ hK₀.le) ht₁
      _ ≤ K*(U r^2/(2*a)*m^2-a/2*(m^2/C^2)) +
          (U r^2/(2*a)*b^2+K*δ/(2*C^2)*m^2-(a-δ)/2*(b^2/C^2)) := by
        linarith only [mul_le_mul_of_nonneg_right hbudget (sq_nonneg m)]
      _ = _ := by field_simp; ring
  have hbnd := energy_bound_integrable_rate ht hY hI hsign
  rw [hIeq] at hbnd
  have hsplit r : ‖B r‖^2 = 2*(P r+T r) := by dsimp [P,T]; linarith only [physical_component_energy_split (B r)]
  have hlo r : P r+T r ≤ Y r := by
    have hp₀ : 0 ≤ P r := by dsimp [P]; positivity
    dsimp [Y]; linarith only [mul_le_mul_of_nonneg_right hK hp₀]
  have hhi r : Y r ≤ K*(P r+T r) := by
    have ht₀ : 0 ≤ T r := by dsimp [T]; positivity
    dsimp [Y]; nlinarith only [mul_le_mul_of_nonneg_right hK ht₀]
  rw [hsplit t,hsplit 0]
  change _ ≤ K*Real.exp (_/a-σ*t)*_
  nlinarith only [hlo t,hbnd,mul_le_mul_of_nonneg_right (hhi 0) (Real.exp_pos ((∫ r in Ioc 0 t, U r^2)/a-σ*t)).le]

/-- A subcritical upper bound on the accumulated squared meridional speed
suffices for uniform exponential decay of the full magnetic energy. The finite
allowance for excess transport affects only the prefactor. -/
theorem weak_energy_decay_mean_meridional_flow {G : Set (E 3)} (geo : Geometry G) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : ℝ}, 0 ≤ α → α < a^2/C^2 → ∃ σ : ℝ, 0 < σ ∧
      ∀ {M L : ℝ}, a ≤ M → 0 ≤ L → ∀ F : ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ {c : Coefficients}, Admissible G c a M L → ∀ U : ℝ → ℝ,
        (∀ t ≥ (0:ℝ), IntegrableOn (fun r => U r^2) (Ioc 0 t) ∧
          (∫ r in Ioc 0 t, U r^2) ≤ F+α*t) →
        (∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), 0 ≤ U r ∧
          ∀ᵐ x ∂volume.restrict G, ‖(withoutAngularVelocity c).velocity r x‖ ≤ U r) →
        ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ t ≥ (0:ℝ),
          ‖B t‖^2 ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨C,hC,h⟩ := weak_energy_bound_integrated_speed geo ha
  have hCp := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro α hα hcrit
  let δ := (a-α*C^2/a)/2
  let σ := (a-δ)/C^2-α/a
  have hh := (lt_div_iff₀ (sq_pos_of_pos hCp)).mp hcrit
  have hδ : 0 < δ := by dsimp [δ]; apply half_pos; apply sub_pos.mpr; exact (div_lt_iff₀ ha).mpr (by nlinarith only [hh])
  have hδa : δ < a := by dsimp [δ]; linarith only [div_nonneg (mul_nonneg hα (sq_nonneg C)) ha.le,ha]
  have hσ : 0 < σ := by dsimp [σ,δ]; field_simp; nlinarith only [hh]
  refine ⟨σ,hσ,?_⟩
  intro M L hM hL F
  obtain ⟨K,hK,hdecay⟩ := h δ hδ hδa hM hL
  refine ⟨K*Real.exp (F/a),mul_pos (zero_lt_one.trans_le hK) (Real.exp_pos _),?_⟩
  intro c hc U hI hU B J sol hs t ht
  have hb := hdecay hc U (fun r hr => (hI r hr).1) hU sol hs t ht
  have he : Real.exp ((∫ r in Ioc 0 t, U r^2)/a-(a-δ)/C^2*t) ≤ Real.exp (F/a)*Real.exp (-σ*t) := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
    have hh' := div_le_div_of_nonneg_right (hI t ht).2 ha.le
    calc
      _ ≤ (F+α*t)/a-(a-δ)/C^2*t := sub_le_sub_right hh' _
      _ = _ := by dsimp [σ]; ring
  nlinarith only [hb,mul_le_mul_of_nonneg_right he (mul_nonneg (zero_le_one.trans hK) (sq_nonneg ‖B 0‖))]

end Cowling.Weak
