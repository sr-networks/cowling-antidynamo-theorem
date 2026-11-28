module

public import Cowling.WeakEvolutionEmf
public import Cowling.WeakEvolutionExistence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The shifted physical Faraday form on a finite interval is coercive in both the magnetic
field and the current. The shift and coercivity constant are uniform in the endpoints and
in every admissible coefficient, including coefficients that are only measurable in time. -/
theorem faraday_evolution_form {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ shift κ : ℝ, 0 < shift ∧ 0 < κ ∧ ∀ {c : Coefficients}, Admissible G c a M L →
    ∀ s T : ℝ, 0 ≤ s → let μ := volume.restrict (Ioc s T)
      ∃ A : Lp (faradayGraph G) 2 μ →L[ℝ] Lp (faradayGraph G) 2 μ,
        (∀ u, κ*‖u‖^2 ≤ inner ℝ (A u) u) ∧ ∀ u, ∀ᵐ t ∂μ, ∀ q : faradayGraph G,
          inner ℝ (A u t) q = shift*inner ℝ (graphMagnetic G (u t)) (graphMagnetic G q) -
            emfPair G c (fun r => graphMagnetic G (u r)) (fun r => graphCurrent G (u r)) (graphCurrent G q) t := by
  have hpower := graph_faraday_garding geo ha hL (η₁ := M)
  let Q := hpower.choose
  have hQ : 0 ≤ Q := hpower.choose_spec.1
  have hp := hpower.choose_spec.2
  let κ := min 1 (a/2)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  refine ⟨Q+1,κ,by positivity,hκ,?_⟩
  intro c hc s T hs
  let μ := volume.restrict (Ioc s T)
  let b := graphMagnetic G
  let k := graphCurrent G
  have hemf := faraday_space_time_emf geo ha hM hL hc s T hs
  let E := hemf.choose
  have hE := hemf.choose_spec
  let A := shiftedEvolutionForm μ b k E (Q+1)
  have hform (u : Lp (faradayGraph G) 2 μ) : ∀ᵐ t ∂μ, ∀ q : faradayGraph G,
      inner ℝ (A u t) q = (Q+1)*inner ℝ (b (u t)) (b q) -
        emfPair G c (fun r => b (u r)) (fun r => k (u r)) (k q) t := by
    filter_upwards [shiftedEvolutionForm_pair μ b k E (Q+1) u,hE u] with t ht he
    intro q
    exact (ht q).trans (congrArg (fun z => (Q+1)*inner ℝ (b (u t)) (b q)-z) (he (k q)))
  refine ⟨A,integrated_form_coercivity μ A κ ?_,hform⟩
  intro u
  have hh := hp c hc (fun r => b (u r)) (fun r => k (u r)) (ae_of_all _ (fun r => faradayGraph_pair (u r)))
  have hμ : μ ≤ volume.restrict (Ici 0) := Measure.restrict_mono (fun _ h => hs.trans h.1.le) (le_refl volume)
  filter_upwards [hform u,ae_mono hμ hh] with t hf hg
  let z := u t
  let p := emfPair G c (fun r => b (u r)) (fun r => k (u r)) (k z) t
  have hnum {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : v ≤ Q*x-(a/2)*y) :
      κ*(x+y) ≤ (Q+1)*x-v := by
    nlinarith only [hz,mul_le_mul_of_nonneg_right (min_le_left 1 (a/2)) hx,
      mul_le_mul_of_nonneg_right (min_le_right 1 (a/2)) hy,show κ = min 1 (a/2) by rfl]
  calc
    κ*‖z‖^2 = κ*(‖b z‖^2+‖k z‖^2) := congrArg (fun w : ℝ => κ*w) (faradayGraph_energy z)
    _ ≤ (Q+1)*‖b z‖^2-p := hnum (sq_nonneg _) (sq_nonneg _) hg
    _ = (Q+1)*inner ℝ (b z) (b z)-p := congrArg (fun w : ℝ => (Q+1)*w-p) (real_inner_self_eq_norm_sq (b z)).symm
    _ = inner ℝ (A u t) z := (hf z).symm

end Cowling.Weak
