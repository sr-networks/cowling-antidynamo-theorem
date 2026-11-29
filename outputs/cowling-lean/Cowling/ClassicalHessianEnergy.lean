module

public import Cowling.ClassicalHessianPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal Classical
namespace Cowling
open Weak

/-- A locally Lipschitz function with compact support has a global
Lipschitz constant. An extra unit of radius separates the support
from the complement of a ball on which a single local constant suffices. -/
theorem compact_locally_lipschitz_global {n : ℕ} {f : E n → ℝ} (hf : LocallyLipschitz f)
    (hs : HasCompactSupport f) : ∃ C : ℝ≥0, LipschitzWith C f := by
  obtain ⟨R,hR₀,hR⟩ := hs.isBounded.exists_pos_norm_le
  let S := closedBall (0:E n) (R+1)
  obtain ⟨A,hA⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (s := S) (isCompact_closedBall ..)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hf.continuous
  let C := max A (Real.toNNReal B)
  have hBC : B ≤ (C:ℝ) := (Real.le_coe_toNNReal B).trans (by exact_mod_cast le_max_right A (Real.toNNReal B))
  have cross (x y : E n) (hy : y ∉ S) : dist (f x) (f y) ≤ C*dist x y := by
    have hY : R+1 < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    have hz : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => by linarith only [hR y h,hY])
    rw [hz,dist_zero_right]
    by_cases hx : x ∈ tsupport f
    · have t := norm_sub_norm_le y x
      rw [←dist_eq_norm,dist_comm y x] at t
      have hd : 1 ≤ dist x y := by linarith only [hR x hx,hY,t]
      exact ((hB x).trans hBC).trans (le_mul_of_one_le_right C.2 hd)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact mul_nonneg C.2 dist_nonneg
  refine ⟨C,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact (hA.weaken (le_max_left ..)).dist_le_mul _ hx _ hy
    · exact cross x y hy
  · simpa only [dist_comm y x,dist_comm (f y) (f x)] using cross y x hx

/-- The squared Frobenius norm of the Cartesian Hessian includes each
mixed derivative with its own ordered pair of coordinate directions. -/
def hessianSquare {n : ℕ} (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, ∑ j, (spatialPartial i (spatialPartial j f) x)^2

/-- A compact potential with locally Lipschitz gradient has equal Hessian
and Laplacian energies if it is twice continuously differentiable almost
everywhere. The statement includes the finiteness of both integrals. -/
theorem compact_hessian_laplacian_energy {n : ℕ} {f : E n → ℝ} (hs : HasCompactSupport f)
    (hl : ∀ i, LocallyLipschitz (spatialPartial i f)) (hd : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 f x) :
    Integrable (hessianSquare f) ∧ Integrable (fun x => (laplacian f x)^2) ∧
      (∫ x, hessianSquare f x) = ∫ x, (laplacian f x)^2 := by
  let P (i j : Fin n) := spatialPartial i (spatialPartial j f)
  have hk (i : Fin n) : HasCompactSupport (spatialPartial i f) := hs.fderiv_apply ℝ _
  choose C hC using fun i => compact_locally_lipschitz_global (hl i) (hk i)
  have hm (i j : Fin n) (p : ENNReal) : MemLp (P i j) p volume := compact_lipschitz_partial_memLp (hC j) (hk j) i p
  have hi (i j k l : Fin n) : Integrable (fun x => P i j x*P k l x) :=
    (memLp_one_iff_integrable.mp (hm i j 1)).mul_of_top_left (hm k l ⊤)
  have sqI (i j : Fin n) : Integrable (fun x => P i j x^2) := by simpa only [pow_two] using hi i j i j
  have H : Integrable (hessianSquare f) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => sqI i j))
  have he (x : E n) : (laplacian f x)^2 = ∑ i, ∑ j, P i i x*P j j x := by
    unfold laplacian; rw [pow_two,Finset.sum_mul]; simp only [Finset.mul_sum,P]
  have I : Integrable (fun x => (laplacian f x)^2) := by
    simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i i j j))
  refine ⟨H,I,?_⟩
  change (∫ x, ∑ i, ∑ j, P i j x^2) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => sqI i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i i j j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => sqI i j),integral_finsetSum _ (fun j _ => hi i i j j)]
  apply Finset.sum_congr rfl
  intro j _
  have h := compact_lipschitz_mixed_pair (hC i) (hC j) (hk i) (hk j) i j
  refine (integral_congr_ae ?_).trans h.symm
  filter_upwards [hd] with x hx
  change P i j x^2 = P i j x*P j i x
  rw [pow_two,show P j i x = P i j x from cartesian_mixed_partials_at hx j i]

/-- Away from the interface the physical potential has its one-sided
smoothness on an open neighbourhood. Smooth interfaces have zero volume. -/
theorem matched_spatial_smooth_ae {n : ℕ} {G : Set (E n)} {k : ℕ∞ω} {w : E n → ℝ}
    (ho : IsOpen G) (hw : SmoothBoundary G) (hm : MatchedSpatialExtensions k G w) :
    ∀ᵐ x ∂volume, ContDiffAt ℝ k w x := by
  have hn : ∀ᵐ x ∂volume, x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero ho hw
  filter_upwards [hn] with x hx
  obtain ⟨U,hU,hu,f,g,hf,hg,ef,eg⟩ := hm x
  by_cases hi : x ∈ G
  · exact (hf.contDiffAt (hU.mem_nhds hu)).congr_of_eventuallyEq
      ((ef.mono (inter_subset_inter_right U subset_closure)).eventuallyEq_of_mem ((hU.inter ho).mem_nhds ⟨hu,hi⟩))
  · have he : x ∈ (closure G)ᶜ := fun h => hx (ho.frontier_eq.symm ▸ ⟨h,hi⟩)
    have hn' : U ∩ (closure G)ᶜ ∈ 𝓝 x := (hU.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hu,he⟩
    exact (hg.contDiffAt (hU.mem_nhds hu)).congr_of_eventuallyEq
      ((eg.mono (inter_subset_inter_right U (compl_subset_compl.mpr subset_closure))).eventuallyEq_of_mem hn')

/-- The global Hessian identity survives multiplication of a physical
transmission potential by any compactly supported smooth cutoff. -/
theorem matched_cutoff_hessian_energy {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    {w χ : E n → ℝ} (hc : ContDiff ℝ 1 w) (hm : MatchedSpatialExtensions 2 G w)
    (hχ : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ) :
    let f := fun x => χ x*w x
    Integrable (hessianSquare f) ∧ Integrable (fun x => (laplacian f x)^2) ∧
      (∫ x, hessianSquare f x) = ∫ x, (laplacian f x)^2 := by
  intro f
  have hm' : MatchedSpatialExtensions 2 G f := by
    intro x
    obtain ⟨U,hU,hx,a,b,ha,hb,ea,eb⟩ := hm x
    exact ⟨U,hU,hx,fun y => χ y*a y,fun y => χ y*b y,hχ.contDiffOn.mul ha,hχ.contDiffOn.mul hb,
      (fun y hy => congrArg (χ y * ·) (ea hy)),(fun y hy => congrArg (χ y * ·) (eb hy))⟩
  exact compact_hessian_laplacian_energy hk.mul_right
    (fun i => (matched_potential_partial ho hw ((hχ.of_le (by decide)).mul hc) hm' i).locallyLipschitz ho)
    (matched_spatial_smooth_ae ho hw hm')

end Cowling
