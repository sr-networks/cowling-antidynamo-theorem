module

public import Cowling.WeakScaleTimeBalance
public import Cowling.WeakScaleInterpolation
public import Cowling.WeakDecayIteration
public import Cowling.WeakInitialApproximation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The time average of total magnetic energy tends uniformly to zero on the
unit ball of initial data. The test scales and the additive constant can
depend on the requested accuracy and the uniform coefficient bounds. -/
theorem unit_mean_magnetic_energy {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∀ δ > (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ‖B 0‖ ≤ 1 →
        ∀ T > (0:ℝ), (∫ r in Ioc 0 T, ‖B r‖^2) ≤ A+δ*T := by
  intro δ hδ
  obtain ⟨U,V,P,hU,hV,hP,hbudget⟩ := unit_solution_energy_budget geo ha hM hL
  obtain ⟨H,hH,hsum⟩ := summed_scale_time_balance geo ha hM hL
  let ε := δ/(2*(V+1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεV : ε*V ≤ δ/2 := by
    have h := div_mul_cancel₀ δ (by positivity : 2*(V+1) ≠ 0)
    change ε*(2*(V+1)) = δ at h
    nlinarith only [h,hε]
  obtain ⟨C,hC,hinterp⟩ := regularized_test_interpolation geo hε hU.le
  obtain ⟨Q,hQ,hcoerc⟩ := regularized_test_coercivity geo
  let F := C*Q
  have hF : 0 ≤ F := mul_nonneg hC hQ.le
  obtain ⟨n,hn'⟩ := exists_nat_gt (1+2*F*H/δ)
  have hn : 0 < (n:ℝ) := lt_trans (by positivity) hn'
  let g := F/(n:ℝ)
  have hg : 0 ≤ g := div_nonneg hF hn.le
  have hgn : g*(n:ℝ) = F := div_mul_cancel₀ _ hn.ne'
  have hgH : g*H ≤ δ/2 := by
    have h := (div_lt_iff₀ hδ).mp (show 2*F*H/δ < (n:ℝ) by linarith only [hn'])
    dsimp only [g]
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [h]
  obtain ⟨A,hA,hmass⟩ := hsum n
  refine ⟨P+ε*V+g*A,by positivity,?_⟩
  intro c hc B J sol hs hb T hT
  obtain ⟨hbound,hbud⟩ := hbudget hc sol hs hb
  obtain ⟨hcur,hmer⟩ := hbud T hT
  let I := Ioc (0:ℝ) T
  let S := fun r => ∑ k ∈ Finset.range n, scaleJoule G k (B r) (J r)
  have hμ := Measure.restrict_mono (show I ⊆ Ici 0 from fun _ z => z.1.le) (le_refl volume)
  have hp : ∀ᵐ r ∂volume.restrict I, ‖B r‖^2 ≤ ‖meridionalProjection (B r)‖^2+ε*‖J r‖^2+g*S r := by
    filter_upwards [ae_mono hμ sol.graph,ae_restrict_mem measurableSet_Ioc] with r hgraph hr
    have hsym := solution_preserves_initial_symmetry geo ha hM hL hc sol hs hr.1.le
    have htest (k : ℕ) : ‖azimuthalProjection (B r)‖^2 ≤ ε*‖J r‖^2+F*scaleJoule G k (B r) (J r) := by
      have hscale : circulationScale k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h := hinterp hgraph hsym (hbound r hr.1.le) (circulationScale_pos k) hscale
      have hq := (hcoerc hgraph hsym (circulationScale_pos k)).1
      calc _ ≤ ε*‖J r‖^2+C*‖nonlinearToroidalTest (circulationScale_pos k) (B r)‖^2 := h
           _ ≤ ε*‖J r‖^2+C*(Q*scaleJoule G k (B r) (J r)) :=
             add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hC)
           _ = _ := by dsimp only [F]; ring
    have htot := Finset.sum_le_sum (s := Finset.range n) (fun k _ => htest k)
    rw [Finset.sum_add_distrib] at htot
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at htot
    rw [←Finset.mul_sum] at htot
    change (n:ℝ)*‖azimuthalProjection (B r)‖^2 ≤ (n:ℝ)*(ε*‖J r‖^2)+F*S r at htot
    have haz : ‖azimuthalProjection (B r)‖^2 ≤ ε*‖J r‖^2+g*S r := by
      apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hn
      calc _ ≤ (n:ℝ)*(ε*‖J r‖^2)+F*S r := htot
           _ = _ := by rw [←hgn]; ring
    linarith only [haz,physical_component_energy_split (B r)]
  have hcont : ContinuousOn B (Icc 0 T) := sol.continuous.mono (fun _ z => z.1)
  have hiE : IntegrableOn (fun r => ‖B r‖^2) I :=
    ((hcont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hiM : IntegrableOn (fun r => ‖meridionalProjection (B r)‖^2) I :=
    (((meridionalProjection.continuous.comp_continuousOn hcont).norm.pow 2).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm := (sol.currentL2 T hT).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  have hiJ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hiS : IntegrableOn S I := integrable_finsetSum _ (fun k _ =>
    (toroidalJoule_integrable (unitCirculationWeight G) (circulationScale_pos k) sol (s := 0) (t := T) le_rfl).const_mul _)
  have hiPair : IntegrableOn (fun r => ‖meridionalProjection (B r)‖^2+ε*‖J r‖^2) I := hiM.add (hiJ.const_mul ε)
  have hi := integral_mono_ae hiE (hiPair.add (hiS.const_mul g)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add hiPair (hiS.const_mul g),integral_add hiM (hiJ.const_mul ε),
    integral_const_mul,integral_const_mul] at hi
  have hsInt : (∫ r in I, S r) ≤ A+H*T := hmass hc sol hs hb T hT
  calc _ ≤ (∫ r in I, ‖meridionalProjection (B r)‖^2)+ε*(∫ r in I, ‖J r‖^2)+g*(∫ r in I, S r) := hi
       _ ≤ P+ε*(V*(1+T))+g*(A+H*T) :=
         add_le_add (add_le_add hmer (mul_le_mul_of_nonneg_left hcur hε.le)) (mul_le_mul_of_nonneg_left hsInt hg)
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hεV hT.le,mul_le_mul_of_nonneg_right hgH hT.le]

/-- Every global finite-energy solution with axisymmetric initial field
satisfies the uniform exponential estimate on the entire physical space. -/
theorem weak_energy_theorem : WeakEnergyTheoremTarget := by
  intro G geo a M L ha hM hL
  obtain ⟨T,hT,hstep⟩ := uniform_half_life_of_mean geo ha hM hL (unit_mean_magnetic_energy geo ha hM hL)
  exact exponential_of_uniform_half_life geo ha hM hL hT hstep

/-- The two conclusions of Theorem 2 hold for the original global Faraday
problem and its full class of compatible finite-energy initial data. -/
theorem weak_theorem_two : WellPosednessTarget ∧ WeakEnergyTheoremTarget :=
  ⟨weak_well_posedness,weak_energy_theorem⟩

end Cowling.Weak
