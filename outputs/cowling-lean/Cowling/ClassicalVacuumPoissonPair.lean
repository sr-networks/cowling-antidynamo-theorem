module

public import Cowling.ClassicalVacuumWallEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem cartesian_gradient_support {n : ℕ} (f : E n → ℝ) : tsupport (gradient f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ hn,map_zero]

theorem cartesian_laplacian_zero_off {n : ℕ} {f : E n → ℝ} {x : E n} (hx : x ∉ tsupport f) :
    laplacian f x = 0 := (cartesian_laplacian_congr_near (notMem_tsupport_iff_eventuallyEq.mp hx)).trans (cartesian_laplacian_constant 0 x)

theorem cartesian_divergence_sub {n : ℕ} {v w : E n → E n} {x : E n}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    divergence (fun y => v y-w y) x = divergence v x-divergence w x := by
  rw [divergence,divergence,divergence,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (fun y => v y i-w y i) x) _ = _
  rw [fderiv_fun_sub (f := fun y => v y i) (g := fun y => w y i) ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).differentiableAt.comp x hv)
    ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).differentiableAt.comp x hw),sub_apply]
  rfl

/-- Green's second identity pairs a general one-sided vacuum function with
a compact ambient scalar. The conductor normal points into the vacuum,
and all bounded vacuum components enter the same formula. -/
theorem ConductorWallArea.exterior_second_green {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) {U Q F : E n → ℝ}
    (hr : ∀ x ∈ (closure G)ᶜ, ContDiffAt ℝ 2 U x) (hs : ∀ x ∈ frontier G, SmoothSideAt 2 U (closure (closure G)ᶜ) x)
    (hq : ∀ y : ↥(frontier G), HasVacuumNormalTrace U y (smoothWallNormal hw y) (Q y))
    (hF : ContDiff ℝ 2 F) (hk : HasCompactSupport F) :
    IntegrableOn (fun x => U x*laplacian F x-F x*laplacian U x) (closure G)ᶜ volume ∧
      -(∫ x in (closure G)ᶜ, U x*laplacian F x-F x*laplacian U x) =
        ∫ x, U x*fderiv ℝ F x (A.normal x)-F x*Q x ∂(A.measure : Measure (E n)) := by
  let D := (closure G)ᶜ
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  let K := tsupport F ∩ closure D
  have hK : IsCompact K := hk.inter_right isClosed_closure
  have hloc (x : E n) (hx : x ∈ K) : SmoothSideAt 2 U (closure D) x := by
    by_cases hi : x ∈ D
    · exact ⟨U,hr x hi,EventuallyEq.rfl⟩
    · exact hs x ((smooth_vacuum_frontier ho hw) ▸ (hD.frontier_eq.symm ▸ ⟨hx.2,hi⟩))
  obtain ⟨B,hB,he⟩ := compact_smooth_side_representative hK hloc
  let V (x : E n) := B x • gradient F x-F x • gradient B x
  have h₁ := (hB.of_le (show 1 ≤ (2:ℕ∞ω) by decide)).smul (cartesian_gradient_c1 hF)
  have h₂ := (hF.of_le (show 1 ≤ (2:ℕ∞ω) by decide)).smul (cartesian_gradient_c1 hB)
  have hV : ContDiff ℝ 1 V := h₁.sub h₂
  have hgk : HasCompactSupport (gradient F) := hk.of_isClosed_subset (isClosed_tsupport _) (cartesian_gradient_support F)
  have hvk : HasCompactSupport V := (hgk.smul_left (f := B)).sub (hk.smul_right (f' := gradient B))
  have hbulk (x : E n) (hx : x ∈ D) : divergence V x = U x*laplacian F x-F x*laplacian U x := by
    rw [cartesian_divergence_sub (v := fun x => B x • gradient F x) (w := fun x => F x • gradient B x) (h₁.differentiable (by decide) _) (h₂.differentiable (by decide) _),
      cartesian_divergence_smul (hB.differentiable (by decide) _) ((cartesian_gradient_c1 hF).differentiable (by decide) _),
      cartesian_divergence_smul (hF.differentiable (by decide) _) ((cartesian_gradient_c1 hB).differentiable (by decide) _)]
    change B x*laplacian F x+inner ℝ (gradient F x) (gradient B x)-
      (F x*laplacian B x+inner ℝ (gradient B x) (gradient F x)) = _
    rw [real_inner_comm (gradient F x) (gradient B x)]
    by_cases hsup : x ∈ tsupport F
    · have he' := he x ⟨hsup,subset_closure hx⟩
      rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (hD.mem_nhds hx) subset_closure)] at he'
      rw [he'.eq_of_nhds,cartesian_laplacian_congr_near he']
      ring
    · rw [cartesian_laplacian_zero_off hsup,image_eq_zero_of_notMem_tsupport hsup]
      ring
  have hwall (x : E n) (hx : x ∈ frontier G) : inner ℝ (A.normal x) (V x) = U x*fderiv ℝ F x (A.normal x)-F x*Q x := by
    let y : ↥(frontier G) := ⟨x,hx⟩
    have hinner (g : E n → ℝ) : inner ℝ (A.normal x) (gradient g x) = fderiv ℝ g x (A.normal x) := by
      rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,real_inner_comm]
    change inner ℝ (A.normal x) (B x • gradient F x-F x • gradient B x) = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hinner,hinner]
    by_cases hsup : x ∈ tsupport F
    · have hxy : x ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho hw).symm ▸ hx)
      have hbq := vacuum_normal_trace_of_side ho hw y (hB.differentiable (by decide) x) (he x ⟨hsup,hxy⟩)
      have hn := vacuum_normal_trace_unique hbq (hq y)
      have hN : fderiv ℝ B x (A.normal x) = Q x := (congrArg (fderiv ℝ B x) (A.normal_eq y)).trans hn
      rw [hN,(he x ⟨hsup,hxy⟩).self_of_nhdsWithin hxy]
    · rw [image_eq_zero_of_notMem_tsupport hsup,fderiv_of_notMem_tsupport ℝ hsup]
      simp
  have hi := (cartesian_divergence_continuous hV).integrable_of_hasCompactSupport (μ := volume) (compact_cartesian_divergence hV hvk).1
  exact ⟨hi.integrableOn.congr (ae_restrict_of_forall_mem hD.measurableSet hbulk),
    (congrArg Neg.neg (setIntegral_congr_fun hD.measurableSet hbulk)).symm.trans
      ((A.exterior_gauss ho hV hvk).trans (integral_congr_ae (A.carried.mono hwall)))⟩

/-- The normal derivative of a compact field minus its harmonic extension
pairs with a boundary datum by integrating the field's vacuum Laplacian
against the harmonic extension of the datum. -/
theorem ConductorWallArea.poisson_source_pair {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {b F : E 5 → ℝ} (H : ClassicalDirichletProfile G b)
    (L : ClassicalDirichletProfile G F) (hF : ContDiff ℝ 2 F) (hk : HasCompactSupport F)
    (hreg : ∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) :
    IntegrableOn (fun x => H.value x*laplacian F x) (closure G)ᶜ volume ∧
      (∫ x, b x*(fderiv ℝ F x (A.normal x)-L.normalDerivative A ho hb x) ∂(A.measure : Measure (E 5))) =
        -(∫ x in (closure G)ᶜ, H.value x*laplacian F x) := by
  obtain ⟨hi,hId⟩ := A.exterior_second_green ho H.harmonic.regular H.regularAtWall (H.normalDerivative_spec A ho hb).2 hF hk
  have hD : IsOpen (closure G)ᶜ := isClosed_closure.isOpen_compl
  have hbulk : (fun x => H.value x*laplacian F x-F x*laplacian H.value x) =ᵐ[volume.restrict (closure G)ᶜ] (fun x => H.value x*laplacian F x) := ae_restrict_of_forall_mem hD.measurableSet (fun x hx => by
    change H.value x*laplacian F x-F x*laplacian H.value x = H.value x*laplacian F x
    rw [H.harmonic.harmonic x hx,mul_zero,sub_zero])
  have hwall : ∀ᵐ x ∂(A.measure : Measure (E 5)), H.value x = b x :=
    A.carried.mono (fun x hx => H.harmonic.boundary x ((smooth_vacuum_frontier ho hw).symm ▸ hx))
  obtain ⟨B,he⟩ := smooth_side_compact_wall_lift hb hreg
  have hc : ∀ᵐ x ∂(A.measure : Measure (E 5)), B x = b x := A.carried.mono (fun x hx => he (frontier_subset_closure hx))
  have hN := (hF.continuous_fderiv (by decide)).clm_apply A.normal_continuous
  have hp {g : E 5 → ℝ} (h : Continuous g) : Integrable (fun x => b x*g x) (A.measure : Measure (E 5)) :=
    (A.integrable_continuous hb (B.continuous.mul h)).congr (hc.mono (fun x hx => congrArg (· * g x) hx))
  have hsym := H.surface_symmetry L A ho hb hreg (fun x _ => ⟨F,(hF.of_le (by decide) : ContDiff ℝ 1 F).contDiffAt,EventuallyEq.rfl⟩)
  refine ⟨hi.congr hbulk,?_⟩
  rw [←integral_congr_ae hbulk, hId]
  have hz : (∫ x, H.value x*fderiv ℝ F x (A.normal x)-F x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5))) =
      ∫ x, b x*fderiv ℝ F x (A.normal x)-F x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5)) :=
    integral_congr_ae (hwall.mono (fun x hx => congrArg (fun u : ℝ => u*fderiv ℝ F x (A.normal x)-F x*H.normalDerivative A ho hb x) hx))
  have hFH : Integrable (fun x => F x*H.normalDerivative A ho hb x) (A.measure : Measure (E 5)) :=
    A.integrable_continuous hb (hF.continuous.mul (H.normalDerivative_spec A ho hb).1)
  simp only [mul_sub]
  rw [hz,integral_sub (hp hN) hFH,
    integral_sub (hp hN) (hp (L.normalDerivative_spec A ho hb).1),hsym]

end Cowling
