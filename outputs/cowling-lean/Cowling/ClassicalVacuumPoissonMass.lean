module

public import Cowling.ClassicalVacuumVolumeCollar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Every compact portion of the vacuum admits a compactly supported
smooth test with a positive constant wall value. Its Laplacian is
nonnegative in the vacuum and has a positive lower bound on that portion. -/
theorem vacuum_constant_wall_volume_test {G K : Set (E 5)} (ho : IsOpen G) (hw : SmoothBoundary G)
    (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ (F : E 5 → ℝ) (c δ : ℝ), 0 < c ∧ 0 < δ ∧ ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x ∈ frontier G, F x = c) ∧ (∀ x ∈ Gᶜ, F x ≤ c) ∧ (∀ x ∈ Gᶜ, 0 ≤ laplacian F x) ∧ ∀ x ∈ K ∩ Gᶜ, δ ≤ laplacian F x := by
  obtain ⟨P,hP,hPk,hΔ,hpos⟩ := vacuum_compact_source_test ho hn hK
  obtain ⟨T,h,hT,hh,hk,hwall,hvac⟩ := smooth_vacuum_volume_collar ho hw hb
  have hgk : HasCompactSupport (gradient P) := hPk.of_isClosed_subset (isClosed_tsupport _) (cartesian_gradient_support P)
  obtain ⟨a,ha,ha'⟩ := (hPk.isCompact_range hP.continuous).isBounded.exists_pos_norm_le
  obtain ⟨b,hb',hb''⟩ := (hgk.isCompact_range (cartesian_gradient_smooth hP).continuous).isBounded.exists_pos_norm_le
  let C := a+2*b+1
  let F (x : E 5) := (T-h x)*P x+C*h x
  have hC : 0 < C := by dsimp [C]; positivity
  have hF : ContDiff ℝ ∞ F := ((contDiff_const.sub hh).mul hP).add (contDiff_const.mul hh)
  have hFk : HasCompactSupport F := hPk.mul_left.add hk.mul_left
  have hformula (x : E 5) : laplacian F x = (T-h x)*laplacian P x+(C-P x)*laplacian h x-
      2*inner ℝ (gradient h x) (gradient P x) := by
    have hg : gradient (fun y => T-h y) x = -gradient h x := by
      apply (InnerProductSpace.toDual ℝ (E 5)).injective
      rw [map_neg,cartesian_gradient_dual,cartesian_gradient_dual]
      simpa only [fderiv_const_apply,zero_sub] using
        (fderiv_fun_sub (f := fun _ : E 5 => T) (g := h) (differentiableAt_const T) (hh.differentiable (by simp) x) (𝕜 := ℝ))
    have dh : ContDiffAt ℝ 2 h x := hh.contDiffAt.of_le (by simp)
    have dP : ContDiffAt ℝ 2 P x := hP.contDiffAt.of_le (by simp)
    rw [show laplacian F x = _ from cartesian_laplacian_add ((contDiffAt_const.sub dh).mul dP) (contDiffAt_const.mul dh),
      cartesian_laplacian_const_mul dh C,cartesian_laplacian_product (contDiffAt_const.sub dh) dP,
      cartesian_laplacian_sub contDiffAt_const dh,cartesian_laplacian_constant,hg,←inner_eq_dot,inner_neg_left]
    ring
  have hlo {x : E 5} (hx : x ∈ Gᶜ) : (T-h x)*laplacian P x + laplacian h x ≤ laplacian F x := by
    obtain ⟨_,hg,_⟩ := hvac x hx
    have H : 0 ≤ laplacian h x := (norm_nonneg _).trans hg
    have hp : P x ≤ a := (le_abs_self _).trans (ha' _ (mem_range_self x))
    have hgrad : ‖gradient P x‖ ≤ b := hb'' _ (mem_range_self x)
    have hm := (real_inner_le_norm (gradient h x) (gradient P x)).trans
      ((mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hg hb'.le))
    have hcoef := mul_le_mul_of_nonneg_right (show 2*b+1 ≤ C-P x by dsimp only [C]; linarith only [hp]) H
    rw [hformula]
    linarith only [hm,hcoef]
  have hstrict (x : E 5) (hx : x ∈ K ∩ Gᶜ) : 0 < laplacian F x := by
    obtain ⟨hs,hg,hS⟩ := hvac x hx.2
    apply lt_of_lt_of_le _ (hlo hx.2)
    by_cases hh' : h x = T
    · rw [hh',sub_self,zero_mul,zero_add]; exact hS hh'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs hh')) (hpos x hx)) ((norm_nonneg _).trans hg)
  have hlc : Continuous (laplacian F) := continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt (hF.contDiffAt.of_le (by simp)))
  obtain ⟨δ,hδ,hl⟩ := (hK.inter_right ho.isClosed_compl).exists_forall_le' hlc.continuousOn hstrict
  refine ⟨F,C*T,δ,mul_pos hC hT,hδ,hF,hFk,fun x hx => by simp only [F,hwall x hx,sub_self,zero_mul,zero_add],?_,?_,hl⟩
  · intro x hx
    have hp : P x ≤ a := (le_abs_self _).trans (ha' _ (mem_range_self x))
    have hPC : P x ≤ C := by dsimp [C]; linarith only [hp,hb']
    have H := mul_le_mul_of_nonneg_left hPC (sub_nonneg.mpr (hvac x hx).1)
    change (T-h x)*P x+C*h x ≤ C*T
    linarith only [H]
  intro x hx
  obtain ⟨hs,hg,_⟩ := hvac x hx
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hs) (hΔ x hx)) ((norm_nonneg _).trans hg)).trans (hlo hx)

/-- The mass of any positive classical harmonic extension on a fixed compact
part of the vacuum is bounded by the mass of its nonnegative wall data.
The same geometric constant applies to every such datum. The flux integral
counts each bounded cavity and the exterior. -/
theorem ConductorWallArea.local_harmonic_mass {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {b : E 5 → ℝ} (H : ClassicalDirichletProfile G b),
      (∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) → (∀ x ∈ closure G, 0 ≤ b x) →
      (∫ x in K ∩ (closure G)ᶜ, H.value x) ≤ M*∫ x, b x ∂(A.measure : Measure (E 5)) := by
  obtain ⟨F,c,δ,hc,hδ,hF,hk,hwall,_,hΔ,hlo⟩ := vacuum_constant_wall_volume_test ho hw hb hn hK
  let D := (closure G)ᶜ
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have hs : Continuous (fun x => fderiv ℝ F x (A.normal x)) := (hF.continuous_fderiv (by simp)).clm_apply A.normal_continuous
  obtain ⟨m,hm⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hs.continuousOn
  let m' := |m|+1
  have hm' : 0 < m' := by dsimp [m']; positivity
  refine ⟨m'/δ,div_pos hm' hδ,?_⟩
  intro b H hbreg hbp
  let ν : Measure (E 5) := A.measure
  let Q := H.normalDerivative A ho hb
  let J (x : E 5) := fderiv ℝ F x (A.normal x)
  have hQ : Continuous Q := (H.normalDerivative_spec A ho hb).1
  have hdsub : D ⊆ Gᶜ := compl_subset_compl.mpr subset_closure
  have hpos := H.harmonic.nonneg hD (fun x hx => hbp x (frontier_subset_closure ((smooth_vacuum_frontier ho hw) ▸ hx)))
  obtain ⟨hi,he⟩ := A.exterior_second_green ho H.harmonic.regular H.regularAtWall (H.normalDerivative_spec A ho hb).2 (hF.of_le (by simp)) hk
  have hbulk : (fun x => H.value x*laplacian F x-F x*laplacian H.value x) =ᵐ[volume.restrict D] fun x => H.value x*laplacian F x :=
    ae_restrict_of_forall_mem hD.measurableSet (fun x hx => by
      change H.value x*laplacian F x-F x*laplacian H.value x = H.value x*laplacian F x
      rw [H.harmonic.harmonic x hx,mul_zero,sub_zero])
  have hI : IntegrableOn (fun x => H.value x*laplacian F x) D volume := hi.congr hbulk
  have hface : (fun x => H.value x*fderiv ℝ F x (A.normal x)-F x*Q x) =ᵐ[ν] fun x => b x*J x-c*Q x :=
    A.carried.mono (fun x hx => by
      change H.value x*J x-F x*Q x = b x*J x-c*Q x
      rw [H.harmonic.boundary x ((smooth_vacuum_frontier ho hw).symm ▸ hx),hwall x hx])
  obtain ⟨B,hB⟩ := smooth_side_compact_wall_lift hb hbreg
  have hbe : (B : E 5 → ℝ) =ᵐ[ν] b := A.carried.mono (fun x hx => hB (frontier_subset_closure hx))
  have hbi : Integrable b ν := (A.integrable_continuous hb B.continuous).congr hbe
  have hbj : Integrable (fun x => b x*J x) ν := (A.integrable_continuous hb (B.continuous.mul hs)).congr
    (hbe.mono (fun x hx => congrArg (· * J x) hx))
  have hcq : Integrable (fun x => c*Q x) ν := (A.integrable_continuous hb hQ).const_mul c
  have hid : -(∫ x in D, H.value x*laplacian F x) = (∫ x, b x*J x ∂ν)-c*(∫ x, Q x ∂ν) := by
    rw [←integral_congr_ae hbulk,he,integral_congr_ae hface,integral_sub hbj hcq,integral_const_mul]
  have hneg : c*(∫ x, Q x ∂ν) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (H.total_flux_nonpos A ho hb hbreg hbp)
  have hsurf : (∫ x, -(b x*J x) ∂ν) ≤ m'*(∫ x, b x ∂ν) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hbj.neg (hbi.const_mul m')
    filter_upwards [A.carried] with x hx
    have hJ : -J x ≤ m' := (neg_le_abs _).trans ((hm x (frontier_subset_closure hx)).trans
      (by dsimp [m']; linarith only [le_abs_self m]))
    change -(b x*J x) ≤ m'*b x
    calc
      _ = b x*(-J x) := (mul_neg ..).symm
      _ ≤ b x*m' := mul_le_mul_of_nonneg_left hJ (hbp x (frontier_subset_closure hx))
      _ = _ := mul_comm ..
  rw [integral_neg] at hsurf
  have hib : IntegrableOn H.value (K ∩ D) volume := ((H.harmonic.continuous.mono inter_subset_right).integrableOn_compact
    (hK.inter_right (isClosed_closure (s := D)))).mono_set (inter_subset_inter_right K subset_closure)
  have hlow : δ*(∫ x in K ∩ D, H.value x) ≤ ∫ x in D, H.value x*laplacian F x := calc
    _ = ∫ x in K ∩ D, δ*H.value x := (integral_const_mul ..).symm
    _ ≤ ∫ x in K ∩ D, H.value x*laplacian F x := by
      apply setIntegral_mono_on (hib.const_mul δ) (hI.mono_set inter_subset_right) (hK.measurableSet.inter hD.measurableSet)
      intro x hx
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hlo x ⟨hx.1,hdsub hx.2⟩) (hpos x (subset_closure hx.2))
    _ ≤ _ := setIntegral_mono_set hI (ae_restrict_of_forall_mem hD.measurableSet
      (fun x hx => mul_nonneg (hpos x (subset_closure hx)) (hΔ x (hdsub hx)))) (ae_of_all _ (fun _ hx => hx.2))
  apply (le_of_mul_le_mul_left (a := δ) _ hδ)
  calc
    _ ≤ m'*(∫ x, b x ∂ν) := by linarith only [hlow,hneg,hid,hsurf]
    _ = _ := by dsimp only [ν]; field_simp

end Cowling
