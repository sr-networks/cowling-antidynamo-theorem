module

public import Cowling.WeakCalculus
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! The curl graph is closed and determines the current uniquely. The spatial
constraints on the initial field hold at every time of an energy-continuous solution. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Cowling.Weak

/-- Testing an energy field against a smooth vector field is a Hilbert space pairing. -/
theorem integral_against_test (B : Field) (f : Test (E 3)) :
    (∫ x, inner ℝ (B x) (f x)) = inner ℝ B (testField f) := by
  rw [L2.inner_def]
  exact integral_congr_ae ((testField_eq_ae f).symm.mono fun x h =>
    congrArg (fun v => inner ℝ (B x) v) h)

/-- Smooth compactly supported tests separate L² vector fields, so distributional
curl determines the graph current uniquely as an element of L². -/
theorem curlGraph_current_unique {G : Set (E 3)} {B J K : Field}
    (hJ : CurlGraph G B J) (hK : CurlGraph G B K) : J = K := by
  apply Lp.ext
  have hcoord (i : Fin 3) (A : Field) :
      LocallyIntegrable (fun x => A x i) volume := by
    have h := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).comp_memLp A
    exact h.locallyIntegrable (by norm_num)
  have he (i : Fin 3) : (fun x => J x i) =ᵐ[volume] fun x => K x i := by
    apply ae_eq_of_integral_contDiff_smul_eq (hcoord i J) (hcoord i K)
    intro g hg hs
    let f : Test (E 3) := ⟨fun x => g x • EuclideanSpace.single i (1 : ℝ),
      hg.smul contDiff_const, hs.smul_right, subset_univ _⟩
    have hid (A : Field) (x) : inner ℝ (A x) (f x) = g x • A x i := by
      change inner ℝ (A x) (g x • EuclideanSpace.single i 1) = _
      simp [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simpa only [hid] using (hJ.curl_eq f).symm.trans (hK.curl_eq f)
  filter_upwards [ae_all_iff.mpr he] with x hx
  ext i
  exact hx i

/-- The distributional curl, solenoidality and vacuum support conditions are closed
under strong convergence in the product of the two global energy spaces. -/
theorem isClosed_curlGraph (G : Set (E 3)) :
    IsClosed {p : Field × Field | CurlGraph G p.1 p.2} := by
  apply IsSeqClosed.isClosed
  intro u p hmem hlim
  have hB := (continuous_fst.tendsto p).comp hlim
  have hJ := (continuous_snd.tendsto p).comp hlim
  have htest {v : ℕ → Field} {b : Field} (hv : Tendsto v atTop (𝓝 b)) (f : Test (E 3)) :
      Tendsto (fun n => ∫ x, inner ℝ (v n x) (f x)) atTop
        (𝓝 (∫ x, inner ℝ (b x) (f x))) := by
    simp_rw [integral_against_test]
    exact hv.inner tendsto_const_nhds
  constructor
  · intro φ
    apply tendsto_nhds_unique (htest hB (gradTest φ))
    exact tendsto_const_nhds.congr (fun n => ((hmem n).solenoidal φ).symm)
  · intro φ
    have he (i : ℕ) := (hmem i).curl_eq φ
    simp_rw [← curlTest_apply] at he ⊢
    exact tendsto_nhds_unique (htest hB (curlTest φ)) ((htest hJ φ).congr (fun n => (he n).symm))
  · obtain ⟨k, _, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
    filter_upwards [ae_restrict_of_ae (s := Gᶜ) hsub,
      ae_all_iff.mpr (fun n : ℕ => (hmem (k n)).vacuum)] with x hx hz
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr (fun n => (hz n).symm))

/-- A curl graph field satisfies the weaker compatibility conditions on initial data. -/
theorem vacuumInitial_of_graph {G : Set (E 3)} (hm : MeasurableSet G) {B J : Field}
    (hg : CurlGraph G B J) : VacuumInitial G B := by
  refine ⟨hg.solenoidal, ?_⟩
  intro φ hs
  rw [hg.curl_eq]
  apply integral_eq_zero_of_ae
  filter_upwards [(ae_restrict_iff' hm.compl).1 hg.vacuum] with x hx
  by_cases hxG : x ∈ G
  · have h₀ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hs h (subset_closure hxG))
    simp [h₀]
  · simp [hx hxG]

/-- Energy continuity propagates global solenoidality and open-vacuum curl freeness
to every nonnegative time, including the initial time. -/
theorem solution_vacuumInitial {G : Set (E 3)} (hm : MeasurableSet G) {c : Coefficients}
    {B J : ℝ → Field} (sol : Solution G c B J) {t : ℝ} (ht : 0 ≤ t) :
    VacuumInitial G (B t) := by
  have ha := sol.graph.mono (fun _ hg => vacuumInitial_of_graph hm hg)
  have htest (f : Test (E 3)) (hf : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      (∫ x, inner ℝ (B s x) (f x)) = 0) : (∫ x, inner ℝ (B t x) (f x)) = 0 := by
    simp_rw [integral_against_test] at hf ⊢
    exact Measure.eqOn_of_ae_eq hf (sol.continuous.inner continuousOn_const) continuousOn_const
      (by simp only [interior_Ici, closure_Ioi]; exact Subset.rfl) ht
  refine ⟨fun φ => htest (gradTest φ) (ha.mono (fun _ h => h.1 φ)), ?_⟩
  intro φ hs
  simp_rw [← curlTest_apply]
  apply htest
  filter_upwards [ha] with s h using by simpa only [curlTest_apply] using h.2 φ hs

/-- The defining distributional constraints can be written as ordinary continuous
Hilbert pairings with compactly supported tests. -/
theorem curlGraph_iff_hilbert_tests {G : Set (E 3)} {B J : Field} :
    CurlGraph G B J ↔
      (∀ φ : Test ℝ, inner ℝ B (testField (gradTest φ)) = 0) ∧
      (∀ φ : Test (E 3), inner ℝ B (testField (curlTest φ)) = inner ℝ J (testField φ)) ∧
      (∀ᵐ x ∂volume.restrict Gᶜ, J x = 0) := by
  simp_rw [← integral_against_test, curlTest_apply]
  exact ⟨fun h => ⟨h.solenoidal, h.curl_eq, h.vacuum⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- The form domain with its current is a closed linear subspace of the product
energy space. Strong product convergence is convergence in the curl graph norm. -/
def curlGraphSubmodule (G : Set (E 3)) : Submodule ℝ (Field × Field) where
  carrier := {p | CurlGraph G p.1 p.2}
  zero_mem' := by
    apply curlGraph_iff_hilbert_tests.mpr
    exact ⟨fun _ => by simp, fun _ => by simp, ae_restrict_of_ae (Lp.coeFn_zero _ _ _)⟩
  add_mem' := by
    intro p q hp hq
    obtain ⟨ps, pc, pv⟩ := curlGraph_iff_hilbert_tests.mp hp
    obtain ⟨qs, qc, qv⟩ := curlGraph_iff_hilbert_tests.mp hq
    apply curlGraph_iff_hilbert_tests.mpr
    refine ⟨fun φ => ?_, fun φ => ?_, ?_⟩
    · change inner ℝ (p.1+q.1) _ = _
      rw [inner_add_left, ps, qs, zero_add]
    · change inner ℝ (p.1+q.1) _ = inner ℝ (p.2+q.2) _
      rw [inner_add_left, inner_add_left, pc, qc]
    · filter_upwards [ae_restrict_of_ae (s := Gᶜ) (Lp.coeFn_add p.2 q.2), pv, qv]
        with x h hp hq
      simpa [Pi.add_apply, hp, hq] using h
  smul_mem' := by
    intro a p hp
    obtain ⟨ps, pc, pv⟩ := curlGraph_iff_hilbert_tests.mp hp
    apply curlGraph_iff_hilbert_tests.mpr
    refine ⟨fun φ => ?_, fun φ => ?_, ?_⟩
    · change inner ℝ (a • p.1) _ = _
      rw [real_inner_smul_left, ps, mul_zero]
    · change inner ℝ (a • p.1) _ = inner ℝ (a • p.2) _
      rw [real_inner_smul_left, real_inner_smul_left, pc]
    · filter_upwards [ae_restrict_of_ae (s := Gᶜ) (Lp.coeFn_smul a p.2), pv] with x h hp
      simpa [Pi.smul_apply, hp] using h

/-- Averaging an actual solution in time produces an admissible Faraday test with
the averaged current on every positive-length interval, including intervals starting at zero. -/
theorem time_average_curlGraph {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    CurlGraph G (⨍ r in Icc s t, B r) (⨍ r in Icc s t, J r) := by
  have hI : Icc s t ⊆ Ici 0 := fun _ hr => hs.trans hr.1
  have hI' : Icc s t ⊆ Icc 0 t := fun _ hr => ⟨hs.trans hr.1, hr.2⟩
  have hb : IntegrableOn B (Icc s t) := (sol.continuous.mono hI).integrableOn_Icc
  have hj₀ : IntegrableOn J (Icc 0 t) := (sol.currentL2 t (hs.trans_lt hst)).integrable (by norm_num)
  have hj := hj₀.mono_set hI'
  have ha : ∀ᵐ r ∂volume.restrict (Icc s t), (B r, J r) ∈ curlGraphSubmodule G :=
    ae_restrict_of_ae_restrict_of_subset hI sol.graph
  have h₀ : volume (Icc s t) ≠ 0 := by simp [Real.volume_Icc, hst]
  have h := (curlGraphSubmodule G).convex.set_average_mem (isClosed_curlGraph G)
    h₀ measure_Icc_lt_top.ne ha (hb.prodMk hj)
  rw [average_pair hb hj] at h
  exact h

end Cowling.Weak
