module

public import Cowling.ClassicalWallExtension
public import Cowling.ClassicalVacuumGreen
public import Cowling.ClassicalLaplacianEquation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem cartesian_gradient_c1 {n : ℕ} {F : E n → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (gradient F) := by
  apply (contDiff_piLp 2).mpr
  exact fun i => (hF.fderiv_right (by decide)).clm_apply contDiff_const

theorem cartesian_divergence_smul {n : ℕ} {g : E n → ℝ} {V : E n → E n} {x : E n}
    (hg : DifferentiableAt ℝ g x) (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => g y • V y) x = g x*divergence V x+inner ℝ (V x) (gradient g x) := by
  rw [inner_eq_dot]
  simp only [divergence,dot,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact cartesian_partial_mul hg ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).differentiableAt.comp x hV) i

/-- A relative representative gives the physical derivative into the vacuum.
Its value is independent of the continuation on the conductor side. -/
theorem vacuum_normal_trace_of_side {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    (x : ↥(frontier G)) {F H : E n → ℝ} (hd : DifferentiableAt ℝ F x)
    (he : F =ᶠ[𝓝[closure (closure G)ᶜ] (x : E n)] H) :
    HasVacuumNormalTrace H x (smoothWallNormal hw x) (fderiv ℝ F x (smoothWallNormal hw x)) := by
  let v := smoothWallNormal hw x
  let L (s : ℝ) : E n := (x : E n)+s • v
  have h0 : L 0 = (x : E n) := by simp [L]
  have hx : (x : E n) ∈ closure (closure G)ᶜ := frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ x.property)
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto L (𝓝[>] (0:ℝ)) (𝓝[closure (closure G)ᶜ] (x : E n)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
      (smooth_wall_normal_ray hw x).2.mono (fun _ h => subset_closure h)⟩
  have hr : (fun s => H (L s)) =ᶠ[𝓝[≥] (0:ℝ)] fun s => F (L s) := by
    change {s | H (L s) = F (L s)} ∈ 𝓝[Ici (0:ℝ)] 0
    rw [←Ioi_insert,mem_nhdsWithin_insert]
    exact ⟨by change H (L 0) = F (L 0); rw [h0]; exact (he.self_of_nhdsWithin hx).symm,hlim.eventually he.symm⟩
  exact (vacuum_normal_trace_of_differential (v := v) hd.hasFDerivAt).congr_of_eventuallyEq_of_mem hr self_mem_Ici

theorem vacuum_normal_trace_unique {n : ℕ} {H : E n → ℝ} {x v : E n} {p q : ℝ}
    (hp : HasVacuumNormalTrace H x v p) (hq : HasVacuumNormalTrace H x v q) : p = q :=
  (hp.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hq.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- The local extensions on a smooth bounded wall define a single continuous
ambient representative of the physical one-sided normal derivative. -/
theorem ConductorWallArea.normal_trace_exists {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) {H : E n → ℝ}
    (hs : ∀ x ∈ frontier G, SmoothSideAt 2 H (closure (closure G)ᶜ) x) :
    ∃ q : E n → ℝ, Continuous q ∧ ∀ y : ↥(frontier G), HasVacuumNormalTrace H y (smoothWallNormal hw y) (q y) := by
  obtain ⟨F,hF,he⟩ := compact_smooth_side_representative (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) hs
  refine ⟨fun x => fderiv ℝ F x (A.normal x),(hF.continuous_fderiv (by decide)).clm_apply A.normal_continuous,fun y => ?_⟩
  dsimp only
  rw [A.normal_eq y]
  exact vacuum_normal_trace_of_side ho hw y (hF.differentiable (by decide) _) (he y y.property)

/-- The exterior Dirichlet integral against an arbitrary compact test equals
the signed wall integral of the classical normal derivative. One-sided
regularity is required only on the wall and harmonicity only in the vacuum. -/
theorem ConductorWallArea.harmonic_surface {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) {f H q : E n → ℝ}
    (hH : VacuumHarmonicExtension (closure G)ᶜ f H)
    (hs : ∀ x ∈ frontier G, SmoothSideAt 2 H (closure (closure G)ᶜ) x)
    (hq : ∀ x : ↥(frontier G), HasVacuumNormalTrace H x (smoothWallNormal hw x) (q x))
    {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    -(∫ x in (closure G)ᶜ, inner ℝ (gradient H x) (gradient g x)) =
      ∫ x, g x*q x ∂(A.measure : Measure (E n)) := by
  let D := (closure G)ᶜ
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  let K := tsupport g ∩ closure D
  have hK : IsCompact K := hk.inter_right isClosed_closure
  have hloc (x : E n) (hx : x ∈ K) : SmoothSideAt 2 H (closure D) x := by
    by_cases hi : x ∈ D
    · exact ⟨H,hH.regular x hi,EventuallyEq.rfl⟩
    · exact hs x ((smooth_vacuum_frontier ho hw) ▸ (hD.frontier_eq.symm ▸ ⟨hx.2,hi⟩))
  obtain ⟨F,hF,he⟩ := compact_smooth_side_representative hK hloc
  let V (x : E n) := g x • gradient F x
  have hV : ContDiff ℝ 1 V := hg.smul (cartesian_gradient_c1 hF)
  have hbulk (x : E n) (hx : x ∈ D) : divergence V x = inner ℝ (gradient H x) (gradient g x) := by
    rw [cartesian_divergence_smul (hg.differentiable (by decide) x) ((cartesian_gradient_c1 hF).differentiable (by decide) x)]
    change g x*laplacian F x+_ = _
    by_cases hsup : x ∈ tsupport g
    · have he' := he x ⟨hsup,subset_closure hx⟩
      rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (hD.mem_nhds hx) subset_closure)] at he'
      have hgrad : gradient F x = gradient H x := (InnerProductSpace.toDual ℝ (E n)).injective (by
        rw [cartesian_gradient_dual,cartesian_gradient_dual,he'.fderiv_eq])
      rw [cartesian_laplacian_congr_near he',hH.harmonic x hx,hgrad,mul_zero,zero_add]
    · have hgrad : gradient g x = 0 := (InnerProductSpace.toDual ℝ (E n)).injective (by
        rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ hsup,map_zero])
      rw [image_eq_zero_of_notMem_tsupport hsup,hgrad,zero_mul,inner_zero_right,inner_zero_right,add_zero]
  have hwall (x : E n) (hx : x ∈ frontier G) : inner ℝ (A.normal x) (V x) = g x*q x := by
    let y : ↥(frontier G) := ⟨x,hx⟩
    change inner ℝ (A.normal x) (g x • gradient F x) = _
    rw [real_inner_smul_right]
    by_cases hsup : x ∈ tsupport g
    · have hxy : x ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ hx)
      have ht := vacuum_normal_trace_of_side ho hw y (hF.differentiable (by decide) x) (he x ⟨hsup,hxy⟩)
      have hn := vacuum_normal_trace_unique ht (hq y)
      change _ = g x*q y
      congr 1
      rw [←hn,←A.normal_eq y,←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,real_inner_comm]
    · rw [image_eq_zero_of_notMem_tsupport hsup,zero_mul,zero_mul]
  exact (congrArg Neg.neg (setIntegral_congr_fun hD.measurableSet hbulk)).symm.trans
    ((A.exterior_gauss ho hV hk.smul_right).trans (integral_congr_ae (A.carried.mono hwall)))

end Cowling
