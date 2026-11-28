module

public import Cowling.WeakTimeCorrelation

@[expose] public section

/-! The integrated Faraday equation controls both endpoints of a convex energy.
Time translation then gives the energy law on the original weak trajectory. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

/-- Convex supporting-plane bounds, square-integrable test currents and almost-everywhere
graph admissibility give an exact unaveraged chain rule between arbitrary endpoints. -/
theorem solution_convex_faraday_chain {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (m : ℝ → ℝ) (F K : ℝ → Field)
    (hm : ContinuousOn m (Ici 0)) (hK : ∀ T > (0:ℝ), MemLp K 2 (volume.restrict (Ioc 0 T)))
    (hgraph : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (F r) (K r))
    (hplane : ∀ r z, 0 ≤ r → r ≤ z →
      inner ℝ (F r) (B z-B r) ≤ m z-m r ∧ m z-m r ≤ inner ℝ (F z) (B z-B r))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun r => emfPair G c B J (K r) r) (Ioc s t) ∧
    m t-m s = ∫ r in Ioc s t, emfPair G c B J (K r) r := by
  obtain ⟨E,hE,hpair⟩ := solution_faraday_source geo hη hη₁ hL hc sol
  let I := Ioc (0:ℝ) (t+1)
  have hT : 0 < t+1 := by linarith
  have hI : MeasurableSet I := measurableSet_Ioc
  have hki : MemLp (I.indicator K) 2 volume := (memLp_indicator_iff_restrict hI.nullMeasurableSet).mpr (hK _ hT)
  have hei : MemLp (I.indicator E) 2 volume := (memLp_indicator_iff_restrict hI.nullMeasurableSet).mpr (hE _ hT)
  let k := hki.toLp (I.indicator K)
  let e := hei.toLp (I.indicator E)
  have hmem : I ⊆ Ici 0 := fun _ h => h.1.le
  have hμ := Measure.restrict_mono hmem (le_refl volume)
  have hgood : ∀ᵐ r ∂volume, r ∈ I → k r = K r ∧ e r = E r ∧ CurlGraph G (F r) (K r) ∧
      ∀ f j : Field, CurlGraph G f j → inner ℝ j (E r) = emfPair G c B J j r := by
    filter_upwards [hki.coeFn_toLp,hei.coeFn_toLp,(ae_restrict_iff' hI).mp (ae_mono hμ hgraph),
      (ae_restrict_iff' hI).mp (ae_mono hμ hpair)] with r hk he hg hp
    intro hr
    exact ⟨hk.trans (indicator_of_mem hr _),he.trans (indicator_of_mem hr _),hg hr,hp hr⟩
  have heq : (fun r => inner ℝ (k r) (e r)) =ᵐ[volume.restrict (Ioc s t)] fun r => emfPair G c B J (K r) r := by
    filter_upwards [ae_restrict_of_ae hgood,ae_restrict_mem measurableSet_Ioc] with r h hr
    have h' := h (show r ∈ I from ⟨hs.trans_lt hr.1,by linarith [hr.2]⟩)
    rw [h'.1,h'.2.1]; exact h'.2.2.2 _ _ h'.2.2.1
  refine ⟨(L2.integrable_inner k e).integrableOn.congr heq,?_⟩
  let v := fun r : ℝ => m (max r 0)
  have hv : Continuous v := hm.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  have h := mass_chain_from_endpoint_flux hv k e hst (by
    intro h hh h₁
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hgood,
      ae_restrict_of_ae ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hgood)] with r hr h₀ h₁'
    have hr₀ : r ∈ I := ⟨hs.trans_lt hr.1,by linarith [hr.2]⟩
    have hr₁ : r+h ∈ I := ⟨by linarith [hr₀.1],by linarith [hr.2]⟩
    have hz₀ := h₀ hr₀
    have hz₁ := h₁' hr₁
    have hstep (z) (hz : CurlGraph G (F z) (K z)) (hkz : k z = K z) :
        inner ℝ (F z) (B (r+h)-B r) = ∫ u in Ioc r (r+h), inner ℝ (k z) (e u) := by
      rw [inner_sub_right,real_inner_comm (B (r+h)) (F z),real_inner_comm (B r) (F z),
        (sol.faraday _ _ hz r (r+h) hr₀.1.le (by linarith)).2]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hgood] with u hu hgood'
      have h' := hgood' (show u ∈ I from ⟨hr₀.1.trans hu.1,hu.2.trans hr₁.2⟩)
      rw [hkz,h'.2.1]; exact (h'.2.2.2 _ _ hz).symm
    have hp := hplane r (r+h) hr₀.1.le (by linarith)
    rw [hstep r hz₀.2.2.1 hz₀.1,hstep (r+h) hz₁.2.2.1 hz₁.1] at hp
    simpa only [v,max_eq_left hr₀.1.le,max_eq_left hr₁.1.le] using hp)
  simpa only [v,max_eq_left hs,max_eq_left (hs.trans hst)] using h.trans (integral_congr_ae heq)

/-- Every finite-energy weak solution satisfies the total magnetic energy identity
at all nonnegative endpoints, with its actual current in the power integral. -/
theorem solution_magnetic_energy_identity {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun r => emfPair G c B J (J r) r) (Ioc s t) ∧
    ‖B t‖^2/2-‖B s‖^2/2 = ∫ r in Ioc s t, emfPair G c B J (J r) r := by
  apply solution_convex_faraday_chain geo hη hη₁ hL hc sol (fun r => ‖B r‖^2/2) B J
    ((sol.continuous.norm.pow 2).div_const 2)
    (fun T hT => (sol.currentL2 T hT).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))) sol.graph _ hs hst
  intro r z _ _
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (B z) (B r)]
  have h := sq_nonneg ‖B r-B z‖
  rw [norm_sub_sq_real,real_inner_comm (B z) (B r)] at h
  constructor <;> linarith only [h]

end Cowling.Weak
