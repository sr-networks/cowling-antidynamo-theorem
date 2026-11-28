module

public import Cowling.WeakGraph
public import Cowling.WeakForm
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The global curl graph carries the Hilbert norm of the magnetic field and current together. -/
def faradayGraph (G : Set (E 3)) : Submodule ℝ (WithLp 2 (Field × Field)) :=
  (curlGraphSubmodule G).comap (WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).toLinearMap

instance (G : Set (E 3)) : CompleteSpace (faradayGraph G) :=
  ((isClosed_curlGraph G).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).continuous).completeSpace_coe

def graphMagnetic (G : Set (E 3)) : faradayGraph G →L[ℝ] Field :=
  (WithLp.fstL 2 ℝ Field Field).comp (faradayGraph G).subtypeL

def graphCurrent (G : Set (E 3)) : faradayGraph G →L[ℝ] Field :=
  (WithLp.sndL 2 ℝ Field Field).comp (faradayGraph G).subtypeL

theorem faradayGraph_pair {G : Set (E 3)} (u : faradayGraph G) :
    CurlGraph G (graphMagnetic G u) (graphCurrent G u) := u.property

def faradayGraphTest {G : Set (E 3)} {b j : Field} (h : CurlGraph G b j) : faradayGraph G :=
  ⟨WithLp.toLp 2 (b,j),h⟩

theorem faradayGraph_energy {G : Set (E 3)} (u : faradayGraph G) :
    ‖u‖^2 = ‖graphMagnetic G u‖^2+‖graphCurrent G u‖^2 := WithLp.prod_norm_sq_eq_of_L2 u.val

theorem faradayGraph_norms {G : Set (E 3)} (u : faradayGraph G) :
    ‖graphMagnetic G u‖ ≤ ‖u‖ ∧ ‖graphCurrent G u‖ ≤ ‖u‖ := by
  have h := faradayGraph_energy u
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [h,sq_nonneg ‖graphCurrent G u‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [h,sq_nonneg ‖graphMagnetic G u‖]

theorem graphMagnetic_injective (G : Set (E 3)) : Function.Injective (graphMagnetic G) := by
  intro u v h
  have hv := faradayGraph_pair v
  rw [←h] at hv
  have hj := curlGraph_current_unique (faradayGraph_pair u) hv
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).injective
  exact Prod.ext h hj

/-- Every field on an energy-continuous Faraday trajectory lies in the magnetic closure
of the admissible graph, including its initial field. -/
theorem solution_field_in_graph_closure {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {t : ℝ} (ht : 0 ≤ t) : B t ∈ closure (range (graphMagnetic G)) := by
  let S := (graphMagnetic G).range.topologicalClosure
  have : CompleteSpace S := (graphMagnetic G).range.isClosed_topologicalClosure.completeSpace_coe
  have h : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), S.starProjection (B r) = B r := by
    filter_upwards [sol.graph] with r hr
    apply S.starProjection_eq_self_iff.mpr
    exact Submodule.le_topologicalClosure _ ⟨faradayGraphTest hr,rfl⟩
  have he := Measure.eqOn_of_ae_eq h (S.starProjection.continuous.comp_continuousOn sol.continuous) sol.continuous
    (by simp only [interior_Ici,closure_Ioi]; exact Subset.rfl) ht
  exact S.starProjection_eq_self_iff.mp he

end Cowling.Weak
