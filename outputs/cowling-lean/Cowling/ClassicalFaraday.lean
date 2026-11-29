module

public import Cowling.ClassicalMaxwell
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Ohm's law specifies the negative electric field in the conductor. A
Faraday test current vanishes in vacuum, so the whole-space electric pairing
agrees with the conductor electromotive power. -/
theorem ohm_graph_pair {G : Set (E 3)} (hG : MeasurableSet G) {c : Coefficients}
    {B J : ℝ → Field} {r : ℝ} {P F K : Field} (hg : CurlGraph G F K)
    (hohm : ∀ᵐ x ∂volume.restrict G, P x = cross3 (c.velocity r x) (B r x)-c.eta (r,x) • J r x) :
    inner ℝ P K = emfPair G c B J K r := by
  rw [L2.inner_def,emfPair,←integral_indicator hG]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hG).mp hohm,(ae_restrict_iff' hG.compl).mp hg.vacuum] with x hi ho
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx,hi hx]
  · rw [indicator_of_notMem hx,ho hx,inner_zero_right]

/-- Each scalar graph pairing supplies its own time derivative. The conductor
power bound makes that derivative integrable and gives the integrated Faraday
law even when no strong time derivative of the magnetic field is available. -/
theorem solution_of_scalar_faraday_pairings {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J : ℝ → Field}
    (hB : ContinuousOn B (Ici 0)) (hJ : ∀ T > (0:ℝ), MemLp J 2 (volume.restrict (Icc 0 T)))
    (hg : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (B r) (J r))
    (hd : ∀ F K, CurlGraph G F K → ∀ r > (0:ℝ), DifferentiableAt ℝ (fun t => inner ℝ (B t) F) r)
    (power : ∀ F K, CurlGraph G F K → ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)),
      deriv (fun t => inner ℝ (B t) F) r = emfPair G c B J K r) :
    Solution G c B J := by
  obtain ⟨V,_,henv⟩ := trajectory_emf_dual_bound geo ha hM hL
  obtain ⟨hm,hpow⟩ := henv c hc B J hB hJ
  refine ⟨hB,hJ,hg,?_⟩
  intro F K hFK s t hs hst
  rcases eq_or_lt_of_le hst with rfl|hlt
  · simp
  let u := fun r => inner ℝ (B r) F
  have hμ := Measure.restrict_mono (show Ioc s t ⊆ Ici 0 from fun _ z => hs.trans z.1.le) (le_refl volume)
  have heq : deriv u =ᵐ[volume.restrict (Ioc s t)] emfPair G c B J K := ae_mono hμ (power F K hFK)
  have hi := (hm t (hs.trans_lt hlt)).mono_measure
    (Measure.restrict_mono (show Ioc s t ⊆ Icc (0:ℝ) t from fun _ z => ⟨hs.trans z.1.le,z.2⟩) (le_refl volume))
  have hint : IntegrableOn (deriv u) (Ioc s t) := by
    apply ((hi.mul_const ‖K‖).integrable (by norm_num)).mono' (measurable_deriv u).aestronglyMeasurable
    filter_upwards [heq,ae_mono hμ hpow] with r h hr
    rw [h]; exact hr K
  have hu : ContinuousOn u (Icc s t) := (hB.mono (fun _ z => hs.trans z.1)).inner continuousOn_const
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hu
    (fun r hr => (hd F K hFK r (hs.trans_lt hr.1)).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr hint)
  rw [intervalIntegral.integral_of_le hlt.le] at hid
  exact ⟨hint.congr heq,hid.symm.trans (integral_congr_ae heq)⟩

/-- A differentiable magnetic trajectory satisfying global Maxwell–Faraday
on compact smooth probes and Ohm's law in the conductor satisfies every
finite-energy Faraday test. Only the coefficients and the field and current
norms are used to prove time integrability of the power. -/
theorem solution_of_differential_maxwell {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J D P : ℝ → Field}
    (hB : ContinuousOn B (Ici 0)) (hJ : ∀ T > (0:ℝ), MemLp J 2 (volume.restrict (Icc 0 T)))
    (hg : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (B r) (J r))
    (hd : ∀ r > (0:ℝ), HasDerivAt B (D r) r)
    (hfaraday : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), HasGlobalCurl (P r) (D r))
    (hohm : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
      P r x = cross3 (c.velocity r x) (B r x)-c.eta (r,x) • J r x) :
    Solution G c B J := by
  have pair (F : Field) (r : ℝ) (hr : 0 < r) : HasDerivAt (fun t => inner ℝ (B t) F) (inner ℝ (D r) F) r := by
    simpa using (hd r hr).inner ℝ (hasDerivAt_const r F)
  apply solution_of_scalar_faraday_pairings geo ha hM hL hc hB hJ hg
    (fun F _ _ r hr => (pair F r hr).differentiableAt)
  intro F K graph
  have hpos : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), 0 < r := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with r h hr using lt_of_le_of_ne hr (Ne.symm h)
  filter_upwards [hfaraday,hohm,hpos] with r curl ohm hr
  exact (pair F r hr).deriv.trans
    ((global_curl_graph_pair curl graph).trans (ohm_graph_pair geo.isOpen.measurableSet graph ohm))

/-- The whole-space current has an exponentially decaying squared integral on
every sliding unit time interval, with constants uniform over the coefficient
class. This supplies a starting space–time bound for classical regularity. -/
theorem current_unit_window_decay {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ s ≥ (0:ℝ),
        (∫ r in Ioc s (s+1), ‖J r‖^2) ≤ C*Real.exp (-σ*s)*‖B 0‖^2 := by
  obtain ⟨K,σ,hK,hσ,he⟩ := weak_energy_theorem G geo a M L ha hM hL
  obtain ⟨_,W,_,hW,hw⟩ := solution_initial_window geo ha hM hL
  refine ⟨W*K,σ,mul_pos hW hK,hσ,?_⟩
  intro c hc B J sol hs s ht
  have hb := (hw (admissible_after hc ht) (sol.after ht)).2.1
  have shift := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) (fun r => ‖J r‖^2) s
  rw [zero_add,add_comm (1:ℝ) s,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith : s ≤ s+1)] at shift
  simp only [zero_add] at hb
  calc _ = (∫ r in Ioc (0:ℝ) 1, ‖J (r+s)‖^2) := shift.symm
       _ ≤ W*‖B s‖^2 := hb
       _ ≤ W*(K*Real.exp (-σ*s)*‖B 0‖^2) := mul_le_mul_of_nonneg_left (he c hc B J sol hs s ht) hW.le
       _ = _ := by ring

end Cowling.Weak
