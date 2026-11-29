module

public import Cowling.ClassicalLaplacianEquation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling
open Weak

/-- The global first derivative of a matched scalar equals the corresponding
one-sided derivative all the way to each smooth wall, on both closed sides. -/
theorem matched_potential_partial {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    {w : E n → ℝ} (h : ContDiff ℝ 1 w) (hm : MatchedSpatialExtensions 2 G w) (i : Fin n) :
    MatchedC1 G (spatialPartial i w) := by
  intro x
  obtain ⟨U,hU,hx,f,g,hf,hg,hef,heg⟩ := hm x
  have hpart {v : E n → ℝ} (hv : ContDiffOn ℝ 2 v U) : ContDiffOn ℝ 1 (spatialPartial i v) U :=
    fun y hy => (cartesian_partial_regular (hv.contDiffAt (hU.mem_nhds hy)) (m := 1) (by decide) i).contDiffWithinAt
  have hc : Continuous (spatialPartial i w) := (h.continuous_fderiv (by decide)).clm_apply continuous_const
  have closed_side {S : Set (E n)} (hS : IsOpen S) {v : E n → ℝ} (hv : ContDiffOn ℝ 2 v U)
      (he : EqOn w v (U ∩ S)) : EqOn (spatialPartial i w) (spatialPartial i v) (U ∩ closure S) := by
    have eq_open : EqOn (spatialPartial i w) (spatialPartial i v) (U ∩ S) := fun y hy =>
      (cartesian_partial_congr_near (he.eventuallyEq_of_mem ((hU.inter hS).mem_nhds hy)) i).eq_of_nhds
    exact eq_open.of_subset_closure hc.continuousOn ((hpart hv).continuousOn.mono inter_subset_left)
      (inter_subset_inter_right U subset_closure) hU.inter_closure
  refine ⟨U,hU,hx,spatialPartial i f,spatialPartial i g,hpart hf,hpart hg,
    closed_side ho hf (hef.mono (inter_subset_inter_right U subset_closure)),?_⟩
  have he := closed_side isClosed_closure.isOpen_compl hg (S := (closure G)ᶜ)
    (fun y hy => heg ⟨hy.1,fun hz => hy.2 (subset_closure hz)⟩)
  rwa [smooth_boundary_vacuum_closure ho hw] at he

/-- For a globally continuously differentiable scalar with piecewise second
regularity, integration by parts twice gives its distributional Laplacian
on the entire space, with integrability against every test. -/
theorem matched_potential_laplacian_pair {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    {w : E n → ℝ} (h : ContDiff ℝ 1 w) (hm : MatchedSpatialExtensions 2 G w)
    (p : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤) :
    Integrable (fun x => laplacian w x*p x) volume ∧
      (∫ x, w x*laplacian p x) = ∫ x, laplacian w x*p x := by
  let T := TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤
  let P (i : Fin n) (v : T) : T := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) v
  have hP (i : Fin n) (v : T) : (P i v : E n → ℝ) = spatialPartial i v := by
    funext y
    change ((TestFunction.fderivCLM ℝ ⊤ ⊤ v) y) (EuclideanSpace.single i 1) = _
    simp [TestFunction.fderivCLM_apply,spatialPartial]
  have hp i := locally_lipschitz_partial_pair h.locallyLipschitz i (P i p)
  have hw' i := locally_lipschitz_partial_pair ((matched_potential_partial ho hw h hm i).locallyLipschitz ho) i p
  have hi (i : Fin n) : Integrable (fun x => w x*spatialPartial i (spatialPartial i p) x) volume := by
    have H := (h.continuous.mul (P i (P i p)).continuous).integrable_of_hasCompactSupport (μ := volume)
      (P i (P i p)).hasCompactSupport.mul_left
    simpa only [hP,Pi.mul_def] using H
  have he (i : Fin n) : (∫ x, w x*spatialPartial i (spatialPartial i p) x) =
      ∫ x, spatialPartial i (spatialPartial i w) x*p x := by
    have H := (hp i).2
    rw [hP] at H
    rw [H,(hw' i).2,neg_neg]
  simp only [laplacian,Finset.sum_mul,Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (hw' i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => (hw' i).1)]
  exact Finset.sum_congr rfl (fun i _ => he i)

/-- The distributional source of the five-dimensional Newton problem is
exactly the conductor-side Laplacian extended by zero. Global first-order
matching cancels every interface contribution, including those of cavities. -/
theorem PhysicalData.distributional_poloidal_laplacian (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 ≤ t) (hwall : MatchedSpatialExtensions 2 d.conductor5 (d.w t))
    (p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤) :
    IntegrableOn (fun y => laplacian (d.wInterior t) y*p y) d.conductor5 ∧
      (∫ y, d.w t y*laplacian p y) = ∫ y in d.conductor5, laplacian (d.wInterior t) y*p y := by
  have ho := (d.lifted_conductor_open_bounded geo).1
  have hw : SmoothBoundary d.conductor5 := geo.liftedBoundary
  obtain ⟨hi,h⟩ := matched_potential_laplacian_pair ho hw (htr t ht).1 hwall p
  have hn : ∀ᵐ y ∂volume, y ∉ frontier d.conductor5 := by
    simpa [ae_iff] using smoothBoundary_volume_zero ho hw
  have he : (fun y => laplacian (d.w t) y*p y) =ᵐ[volume]
      d.conductor5.indicator (fun y => laplacian (d.wInterior t) y*p y) := by
    filter_upwards [hn] with y hy
    by_cases hin : y ∈ d.conductor5
    · have eq_near : d.wInterior t =ᶠ[𝓝 y] d.w t :=
        Filter.mem_of_superset (ho.mem_nhds hin) (fun z hz => (hm t ht z (subset_closure hz)).1)
      rw [indicator_of_mem hin,cartesian_laplacian_congr_near eq_near]
    · have hvac : y ∉ closure d.conductor5 := fun hc => hy (ho.frontier_eq.symm ▸ ⟨hc,hin⟩)
      simp [hin,hv t ht y hvac]
  refine ⟨(integrable_indicator_iff ho.measurableSet).mp (hi.congr he),?_⟩
  rw [h,integral_congr_ae he,integral_indicator ho.measurableSet]

end Cowling
