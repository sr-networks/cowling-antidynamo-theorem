module

public import Cowling.WeakUniqueness

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Subtracting two Faraday equations with different coefficients gives the
energy law for the difference, including the field in the entire vacuum. -/
theorem solution_difference_energy_identity {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c d : Coefficients}
    (hc : Admissible G c a M L) (hd : Admissible G d a M L)
    {B J F K : ℝ → Field} (u : Solution G c B J) (v : Solution G d F K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let p := fun r => emfPair G c B J (J r-K r) r - emfPair G d F K (J r-K r) r
    IntegrableOn p (Ioc s t) ∧
      ‖B t-F t‖^2/2-‖B s-F s‖^2/2 = ∫ r in Ioc s t, p r := by
  obtain ⟨E,hE,hp⟩ := solution_faraday_source geo ha hM hL hc u
  obtain ⟨E',hE',hp'⟩ := solution_faraday_source geo ha hM hL hd v
  let power := fun j r => emfPair G c B J j r-emfPair G d F K j r
  refine graph_faraday_chain (G := G) (B-F) (E-E') power (fun T hT => (hE T hT).sub (hE' T hT)) ?_ ?_
    (fun r => ‖(B-F) r‖^2/2) (B-F) (J-K) (((u.continuous.sub v.continuous).norm.pow 2).div_const 2)
    (fun T hT => ((u.currentL2 T hT).sub (v.currentL2 T hT)).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))) ?_ ?_ hs hst
  · filter_upwards [hp,hp'] with r he he'
    intro f j hg
    simp only [Pi.sub_apply,inner_sub_right,he _ _ hg,he' _ _ hg,power]
  · intro f j hg l z hl hlz
    obtain ⟨hi,h⟩ := u.faraday f j hg l z hl hlz
    obtain ⟨hi',h'⟩ := v.faraday f j hg l z hl hlz
    simp only [power,Pi.sub_apply,inner_sub_left,integral_sub hi hi']
    linarith only [h,h']
  · filter_upwards [u.graph,v.graph] with r hu hv
    exact (curlGraphSubmodule G).sub_mem (x := (B r,J r)) (y := (F r,K r)) hu hv
  · intro r z _ _
    let b := (B-F) r
    let f := (B-F) z
    change inner ℝ b (f-b) ≤ ‖f‖^2/2-‖b‖^2/2 ∧ ‖f‖^2/2-‖b‖^2/2 ≤ inner ℝ f (f-b)
    rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm f b]
    have h := sq_nonneg ‖b-f‖
    rw [norm_sub_sq_real,real_inner_comm f b] at h
    constructor <;> linarith only [h]

/-- This is the power in the equation for the difference between two solutions. -/
def differencePower (G : Set (E 3)) (c d : Coefficients) (B J F K : ℝ → Field) (r : ℝ) : ℝ :=
  emfPair G c B J (J r-K r) r - emfPair G d F K (J r-K r) r

/-- The error in the coefficient comparison is evaluated on the reference field
and current alone. A uniform fraction of the difference-current dissipation survives. -/
theorem difference_power_bound {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ} (ha : 0 < a)
    (hL : 0 ≤ L) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {c d : Coefficients}, Admissible G c a M L → Admissible G d a M L →
      ∀ {B J F K : ℝ → Field}, Solution G c B J → Solution G d F K →
      ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), differencePower G c d B J F K r
        + a/4*‖J r-K r‖^2 ≤ Q*‖B r-F r‖^2 +
          ‖conductorEmf G c F K r-conductorEmf G d F K r‖^2/a := by
  obtain ⟨Q,hQ,h⟩ := graph_faraday_garding geo ha hL (η₁ := M)
  refine ⟨Q,hQ,?_⟩
  intro c d hc hd B J F K u v
  have hg : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), CurlGraph G ((B-F) r) ((J-K) r) := by
    filter_upwards [u.graph,v.graph] with r hu hv
    exact (curlGraphSubmodule G).sub_mem (x := (B r,J r)) (y := (F r,K r)) hu hv
  filter_upwards [h c hc (B-F) (J-K) hg,conductorEmf_sub geo ha hL hc B J F K,
    conductorEmf_pair geo ha hL hc B J,conductorEmf_pair geo ha hL hc (B-F) (J-K),
    conductorEmf_pair geo ha hL hd F K] with r hg' hs h₁ h₂ h₃
  let j := J r-K r
  let e := conductorEmf G c F K r-conductorEmf G d F K r
  have he : differencePower G c d B J F K r =
      emfPair G c (B-F) (J-K) j r+inner ℝ j e := by
    simp only [differencePower,j,e,←h₁,←h₂,←h₃,hs,inner_sub_right]; ring
  have hy : ‖j‖*‖e‖ ≤ a/4*‖j‖^2+‖e‖^2/a := by
    field_simp; nlinarith only [sq_nonneg (a*‖j‖-2*‖e‖)]
  change emfPair G c (B-F) (J-K) j r ≤ Q*‖B r-F r‖^2-a/2*‖j‖^2 at hg'
  rw [he]
  change _ + a/4*‖j‖^2 ≤ _ + ‖e‖^2/a
  nlinarith only [hg',real_inner_le_norm j e,hy]

/-- This nonnegative scalar records precisely the power left after subtracting
the uniform growth allowance and reserving current dissipation. Its measurability
follows directly from the weak energy equation. -/
def powerExcess (G : Set (E 3)) (c d : Coefficients) (B J F K : ℝ → Field) (a Q r : ℝ) : ℝ :=
  max 0 (differencePower G c d B J F K r + a/4*‖J r-K r‖^2-Q*‖B r-F r‖^2)

theorem powerExcess_integrable {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c d : Coefficients}
    (hc : Admissible G c a M L) (hd : Admissible G d a M L)
    {B J F K} (u : Solution G c B J) (v : Solution G d F K) (Q : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (powerExcess G c d B J F K a Q) (Ioc 0 T) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hi : Integrable (differencePower G c d B J F K) μ :=
    (solution_difference_energy_identity geo ha hM hL hc hd u v le_rfl hT.le).1
  have hj := ((u.currentL2 T hT).sub (v.currentL2 T hT)).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  have hk := (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj
  have hc' := (u.continuous.sub v.continuous).norm.pow 2
  have hb : IntegrableOn (fun r => ‖(B-F) r‖^2) (Icc 0 T) := (hc'.mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ h => h.1)).integrableOn_compact isCompact_Icc
  have hI := ((hi.add (hk.const_mul (a/4))).sub ((hb.mono_set Ioc_subset_Icc_self).const_mul Q))
  exact (integrable_zero _ _ _).sup hI

set_option maxHeartbeats 1000000 in
/-- The energy and the integrated Joule loss of a difference are controlled
simultaneously, uniformly up to the prescribed time. -/
theorem solution_stability_budget {G : Set (E 3)} (geo : Geometry G) {a M L Q : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hQ : 0 ≤ Q) {c d : Coefficients}
    (hc : Admissible G c a M L) (hd : Admissible G d a M L)
    {B J F K : ℝ → Field} (u : Solution G c B J) (v : Solution G d F K) {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖B t-F t‖^2/2+a/4*(∫ r in Ioc 0 t, ‖J r-K r‖^2) ≤ Real.exp (2*Q*T)*
      (‖B 0-F 0‖^2/2+∫ r in Ioc 0 T, powerExcess G c d B J F K a Q r) := by
  let E := fun r => ‖B r-F r‖^2/2
  let j := fun r => ‖J r-K r‖^2
  let X := powerExcess G c d B J F K a Q
  let S := fun f : ℝ → ℝ => fun z : ℝ => ∫ r in Ioc 0 z, f r
  let A := fun z => E z+a/4*S j z
  let H := fun z => Real.exp (2*Q*z)*(E 0+S X z)
  have hsub : Ioc 0 t ⊆ Ioc 0 T := fun _ h => ⟨h.1,h.2.trans ht.2⟩
  have hiX := powerExcess_integrable geo ha hM hL hc hd u v Q hT
  have hj := ((u.currentL2 T hT).sub (v.currentL2 T hT)).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  have hij : IntegrableOn j (Ioc 0 T) := (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj
  have prim (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc 0 T)) := faraday_observation_ac (v := S f)
    ht.1 (hf.mono_set hsub) (by intro r _; simp [S])
  obtain ⟨hcj,hj'⟩ := prim j hij
  obtain ⟨hcX,hX'⟩ := prim X hiX
  obtain ⟨hcE,hE'⟩ := faraday_observation_ac (v := E) ht.1
    (solution_difference_energy_identity geo ha hM hL hc hd u v le_rfl ht.1).1
    (fun r hr => (solution_difference_energy_identity geo ha hM hL hc hd u v le_rfl hr.1).2)
  have hcA : AbsolutelyContinuousOnInterval A 0 t := hcE.add (hcj.const_mul (a/4))
  have hcW : AbsolutelyContinuousOnInterval (fun z : ℝ => Real.exp (2*Q*z)) 0 t := by
    apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => E 0) 0 t :=
    (LipschitzWith.const (E 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hcH : AbsolutelyContinuousOnInterval H 0 t := hcW.mul (hc₀.add hcX)
  have hzX r : 0 ≤ X r := le_max_left ..
  have hzj r : 0 ≤ S j r := integral_nonneg (fun _ => sq_nonneg _)
  have hzE : 0 ≤ E 0 := by dsimp [E]; positivity
  have hzero : A 0 ≤ H 0 := by simp [A,H,S]
  have hb : A t ≤ H t := by
    apply ac_damped_comparison (κ := -(2*Q)) ht.1 hcA hcH hzero
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hE',hj',hX',ae_restrict_mem measurableSet_Ioc] with z he hh hx hzt
    have hw := (((hasDerivAt_id' z).const_mul (2*Q)).exp)
    have hda := (he.add (hh.const_mul (a/4))).deriv
    have hdh := (hw.mul (hx.const_add (E 0))).deriv
    change deriv A z = differencePower G c d B J F K z+a/4*j z at hda
    change deriv H z = Real.exp (2*Q*z)*(2*Q*1)*(E 0+S X z)+Real.exp (2*Q*z)*X z at hdh
    have hx' : differencePower G c d B J F K z+a/4*j z-Q*‖B z-F z‖^2 ≤ X z := le_max_right ..
    have hwX : X z ≤ Real.exp (2*Q*z)*X z := by
      simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp (by nlinarith only [mul_nonneg hQ hzt.1.le] : 0 ≤ 2*Q*z)) (hzX z)
    rw [hda,hdh]; dsimp [A,H,E]
    nlinarith only [hwX,hx',mul_nonneg (mul_nonneg hQ ha.le) (hzj z)]
  have hxsub : S X t ≤ S X T :=
    setIntegral_mono_set hiX (ae_of_all _ hzX) (ae_of_all _ hsub)
  have hwsub := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*Q))
  exact hb.trans (mul_le_mul hwsub (add_le_add (le_refl (E 0)) hxsub)
    (add_nonneg hzE (integral_nonneg hzX)) (Real.exp_pos _).le)

end Cowling.Weak
