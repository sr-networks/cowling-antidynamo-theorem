module

public import Cowling.WeakUniformMagneticEnergy
public import Cowling.WeakTimeRestart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Scaling both the magnetic field and the current preserves the original
weak equation against every graph test, including the cavity flux tests. -/
theorem Solution.scale {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) (d : ℝ) : Solution G c (fun t => d • B t) (fun t => d • J t) := by
  refine ⟨sol.continuous.const_smul d,fun T hT => (sol.currentL2 T hT).const_smul d,
    sol.graph.mono (fun _ hg => faradayGraph_pair (d • faradayGraphTest hg)),?_⟩
  intro F K hg s t hs hst
  obtain ⟨hi,he⟩ := sol.faraday F K hg s t hs hst
  have hpow (r : ℝ) : emfPair G c (fun z => d • B z) (fun z => d • J z) K r = d*emfPair G c B J K r := by
    simp only [emfPair,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := G) (Lp.coeFn_smul d (B r)),ae_restrict_of_ae (s := G) (Lp.coeFn_smul d (J r))] with x hb hj
    rw [hb,hj,Pi.smul_apply,Pi.smul_apply,←real_inner_smul_left]
    congr 1
    rw [smul_sub,smul_comm (c.eta (r,x)) d]
    congr 1
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  have hp : emfPair G c (fun z => d • B z) (fun z => d • J z) K = fun r => d*emfPair G c B J K r := funext hpow
  rw [hp]
  refine ⟨hi.const_mul d,?_⟩
  simp only [real_inner_smul_left,integral_const_mul,←mul_sub,he]

/-- The total current has a linear-in-time integral bound at unit initial
energy. The meridional field has a finite integral of squared norm on the half-line. -/
theorem unit_solution_energy_budget {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ U V P : ℝ, 0 < U ∧ 0 < V ∧ 0 ≤ P ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ‖B 0‖ ≤ 1 →
      (∀ t ≥ (0:ℝ), ‖B t‖ ≤ U) ∧ ∀ T > (0:ℝ),
        (∫ r in Ioc 0 T, ‖J r‖^2) ≤ V*(1+T) ∧ (∫ r in Ioc 0 T, ‖meridionalProjection (B r)‖^2) ≤ P := by
  obtain ⟨K,hK,henergy⟩ := weak_total_magnetic_energy_bounded geo ha hM hL
  obtain ⟨Q,hQ,hgard⟩ := uniform_faraday_garding geo ha hL (η₁ := M)
  obtain ⟨P,hP,hmer⟩ := solution_integrated_meridional_field geo ha hM hL
  let U := 1+K
  let V := (1+2*Q*K)/a
  let C := ‖meridionalProjection‖*U
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hU.le
  refine ⟨U,V,C*P,hU,hV,mul_nonneg hC hP.le,?_⟩
  intro c hc B J sol hs hb
  have h₀ : ‖B 0‖^2 ≤ 1 := by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hb
  have hsq t (ht : 0 ≤ t) := (henergy hc sol hs t ht).trans (mul_le_of_le_one_right hK.le h₀)
  have hnorm t (ht : 0 ≤ t) : ‖B t‖ ≤ U := by dsimp [U]; nlinarith only [hsq t ht,hK,sq_nonneg (‖B t‖-1)]
  refine ⟨hnorm,?_⟩
  intro T hT
  let I := Ioc (0:ℝ) T
  have hμ := Measure.restrict_mono (show I ⊆ Ici 0 from fun _ z => z.1.le) (le_refl volume)
  have hm := (sol.currentL2 T hT).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  have hiJ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hlen : volume.real I = T := by simp [I,Real.volume_real_Ioc_of_le hT.le]
  constructor
  · obtain ⟨hiP,hid⟩ := solution_magnetic_energy_identity geo ha hM hL hc sol (s := 0) le_rfl hT.le
    have hsign : ∀ᵐ r ∂volume.restrict I, emfPair G c B J (J r) r ≤ Q*K-a/2*‖J r‖^2 := by
      filter_upwards [ae_mono hμ (hgard c hc B J sol),ae_restrict_mem measurableSet_Ioc] with r h hr
      exact h.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (hsq r hr.1.le) hQ) _)
    have hiK : IntegrableOn (fun _ : ℝ => Q*K) I := by dsimp [I]; exact integrable_const _
    have h := integral_mono_ae hiP (hiK.sub (hiJ.const_mul (a/2))) hsign
    simp only [Pi.sub_apply] at h
    rw [integral_sub hiK (hiJ.const_mul _),setIntegral_const,smul_eq_mul,hlen,integral_const_mul,←hid] at h
    change _ ≤ ((1+2*Q*K)/a)*(1+T)
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith only [h,h₀,sq_nonneg ‖B T‖,hT,mul_nonneg hQ hK.le]
  · let f := fun r => ‖meridionalProjection (B r)‖
    have hf : ContinuousOn f (Icc 0 T) := (meridionalProjection.continuous.comp_continuousOn (sol.continuous.mono (fun _ z => z.1))).norm
    have hi : IntegrableOn f I := (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hi₂ : IntegrableOn (fun r => f r^2) I := ((hf.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hle : ∀ᵐ r ∂volume.restrict I, f r^2 ≤ C*f r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hbound := (meridionalProjection.le_opNorm (B r)).trans (mul_le_mul_of_nonneg_left (hnorm r hr.1.le) (norm_nonneg _))
      rw [pow_two]; exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    have h := integral_mono_ae hi₂ (hi.const_mul C) hle
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hmer hc sol hs le_rfl hT.le).trans (mul_le_of_le_one_right hP.le hb)) hC)

/-- Uniformly small long-time mean energy on the unit ball gives a common
time at which every solution loses at least half its initial energy. -/
theorem uniform_half_life_of_mean {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hmean : ∀ δ > (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ‖B 0‖ ≤ 1 → ∀ T > (0:ℝ),
        (∫ r in Ioc 0 T, ‖B r‖^2) ≤ A+δ*T) :
    ∃ T > (0:ℝ), ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J →
      Axisymmetric (B 0) → ‖B T‖^2 ≤ (1/2)*‖B 0‖^2 := by
  obtain ⟨K,hK,henergy⟩ := weak_total_magnetic_energy_bounded geo ha hM hL
  let δ := 1/(4*K)
  have hd : 0 < δ := div_pos zero_lt_one (by positivity)
  obtain ⟨A,hA,hm⟩ := hmean δ hd
  let T := 1+4*K*A
  have hT : 0 < T := by dsimp [T]; positivity
  have hunit {c : Coefficients} (hc : Admissible G c a M L) {B J : ℝ → Field} (sol : Solution G c B J)
      (hs : Axisymmetric (B 0)) (hb : ‖B 0‖ ≤ 1) : ‖B T‖^2 ≤ 1/2 := by
    have hrestart (r : ℝ) (hr : r ∈ Ioc (0:ℝ) T) : ‖B T‖^2 ≤ K*‖B r‖^2 := by
      have hsym := solution_preserves_initial_symmetry geo ha hM hL hc sol hs hr.1.le
      have h := henergy (admissible_after hc hr.1.le) (sol.after hr.1.le) (by simpa using hsym)
        (T-r) (sub_nonneg.mpr hr.2)
      simpa using h
    have hi : IntegrableOn (fun r => ‖B r‖^2) (Icc 0 T) :=
      ((sol.continuous.mono (fun _ z => z.1)).norm.pow 2).integrableOn_compact isCompact_Icc
    have hconst : IntegrableOn (fun _ : ℝ => ‖B T‖^2) (Ioc 0 T) := integrable_const _
    have h := integral_mono_ae hconst ((hi.mono_set Ioc_subset_Icc_self).const_mul K) ((ae_restrict_mem measurableSet_Ioc).mono hrestart)
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hT.le,sub_zero,integral_const_mul] at h
    have hbound := h.trans (mul_le_mul_of_nonneg_left (hm hc sol hs hb T hT) hK.le)
    have hid : K*δ = 1/4 := by dsimp [δ]; field_simp
    have hA' : K*A ≤ T/4 := by dsimp [T]; linarith
    apply le_of_mul_le_mul_left (a := T) _ hT
    nlinarith only [hbound,hA',congrArg (fun z : ℝ => z*T) hid]
  refine ⟨T,hT,?_⟩
  intro c hc B J sol hs
  by_cases hz : ‖B 0‖ = 0
  · simpa [hz] using henergy hc sol hs T hT.le
  · let d := ‖B 0‖⁻¹
    have hd' : 0 < d := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    have hnorm : ‖d • B 0‖ = 1 := by rw [norm_smul,Real.norm_of_nonneg hd'.le]; exact inv_mul_cancel₀ hz
    have hsym : Axisymmetric (d • B 0) := axisymmetricSubmodule.smul_mem d hs
    have h := hunit hc (sol.scale d) hsym hnorm.le
    change ‖d • B T‖^2 ≤ 1/2 at h
    rw [norm_smul,Real.norm_of_nonneg hd'.le,mul_pow] at h
    have hid : d^2*‖B 0‖^2 = 1 := by rw [←mul_pow,show d*‖B 0‖ = 1 from inv_mul_cancel₀ hz,one_pow]
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖B 0‖),congrArg (fun z : ℝ => z*‖B T‖^2) hid]

/-- Iterating a uniform half-life at successive restart times gives an
exponential bound at every time, with the original coefficient quantifiers. -/
theorem exponential_of_uniform_half_life {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T)
    (hstep : ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J →
      Axisymmetric (B 0) → ‖B T‖^2 ≤ (1/2)*‖B 0‖^2) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ c, Admissible G c a M L → ∀ B J,
      Solution G c B J → Axisymmetric (B 0) → ∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨K,hK,henergy⟩ := weak_total_magnetic_energy_bounded geo ha hM hL
  let σ := Real.log 2/T
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hσ : 0 < σ := div_pos hlog hT
  refine ⟨2*K,σ,by positivity,hσ,?_⟩
  intro c hc B J sol hs t ht
  have hsym r (hr : 0 ≤ r) : Axisymmetric ((fun s => B (s+r)) 0) := by
    simpa using solution_preserves_initial_symmetry geo ha hM hL hc sol hs hr
  have hgrid (n : ℕ) : ‖B (n*T)‖^2 ≤ (1/2:ℝ)^n*‖B 0‖^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ)*T := by positivity
      have h := hstep (admissible_after hc hn) (sol.after hn) (hsym _ hn)
      simp only [zero_add] at h
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*T) T,pow_succ (1/2:ℝ) n]
      nlinarith only [h,ih]
  let n := ⌊t/T⌋₊
  have hn : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hnext : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  have hpos : 0 ≤ (n:ℝ)*T := by positivity
  have h := henergy (admissible_after hc hpos) (sol.after hpos) (hsym _ hpos) (t-n*T) (sub_nonneg.mpr hn)
  simp only [sub_add_cancel,zero_add] at h
  have hcoef : (1/2:ℝ)^n ≤ 2*Real.exp (-σ*t) := by
    have he : Real.exp (-Real.log 2) = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; ring
    have hid : σ*T = Real.log 2 := div_mul_cancel₀ _ hT.ne'
    rw [←he,←Real.exp_nat_mul,show 2*Real.exp (-σ*t) = Real.exp (Real.log 2+(-σ*t)) by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hnext.le hσ.le,hid,congrArg (fun z : ℝ => z*(n:ℝ)) hid]
  exact h.trans ((mul_le_mul_of_nonneg_left (hgrid n) hK.le).trans (by
    calc K*((1/2:ℝ)^n*‖B 0‖^2) ≤ K*((2*Real.exp (-σ*t))*‖B 0‖^2) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hK.le
         _ = _ := by ring))

end Cowling.Weak
