module

public import Cowling.WeakPositivePart
public import Cowling.WeakPotential

@[expose] public section

/-! The two weighted components of the meridional curl determine the entire
poloidal energy jet. The resulting inverse takes values in the space where
positive parts are admissible. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

/-- Compactly supported signed test jets form a real vector space. -/
def poloidalTestCore : Submodule ℝ PoloidalJet where
  carrier := {u | ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ meridianHalf ∧ RepresentsPoloidalJet φ u}
  zero_mem' := by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,by simp,?_⟩
    intro i
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict meridianHalf)] with x hx
    change (0 : MeridianL2) x = _
    rw [hx]
    fin_cases i <;> simp [poloidalComponents,meridianD]
  add_mem' := by
    rintro u v ⟨f,hf,hk,hs,hu⟩ ⟨g,hg,hl,ht,hv⟩
    refine ⟨f+g,hf.add hg,hk.add hl,(tsupport_binop_subset (·+·) (zero_add (0:ℝ)) f g).trans (union_subset hs ht),?_⟩
    intro i
    filter_upwards [Lp.coeFn_add (u i) (v i),hu i,hv i] with x hx hy hz
    change (u i+v i) x = _
    rw [hx,Pi.add_apply,hy,hz]
    have hd (w) : meridianD w (f+g) x = meridianD w f x+meridianD w g x := by
      unfold meridianD; rw [fderiv_add (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]; rfl
    fin_cases i <;> simp [poloidalComponents,hd,add_div,mul_add]
  smul_mem' := by
    rintro k u ⟨f,hf,hc,hs,hu⟩
    refine ⟨fun x => k*f x,contDiff_const.mul hf,hc.mul_left,
      (tsupport_smul_subset_right (fun _ => k) f).trans hs,?_⟩
    intro i
    filter_upwards [Lp.coeFn_smul k (u i),hu i] with x hx hy
    change (k • u i) x = _
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
    have hd (w) : meridianD w (fun y => k*f y) x = k*meridianD w f x := by
      unfold meridianD
      change fderiv ℝ (k • f) x w = _
      rw [fderiv_const_smul_field]; rfl
    fin_cases i <;> simp [poloidalComponents,hd] <;> ring

/-- This closed subspace is the signed cylindrical energy space. -/
def poloidalEnergySpace : Submodule ℝ PoloidalJet := poloidalTestCore.topologicalClosure

theorem poloidalEnergySpace_carrier : (poloidalEnergySpace : Set PoloidalJet) = signedPoloidalTests := rfl

/-- The positive part of a difference of energy potentials is an admissible
comparison test, and its pairing with the difference is its squared form norm. -/
theorem poloidal_difference_positive_test {u v : PoloidalJet} (hu : u ∈ signedPoloidalTests)
    (hv : v ∈ signedPoloidalTests) : positivePoloidalJet (u-v) ∈ positivePoloidalTests ∧
      poloidalJetPair (u-v) (positivePoloidalJet (u-v)) =
        poloidalJetPair (positivePoloidalJet (u-v)) (positivePoloidalJet (u-v)) :=
  ⟨positive_part_admissible (poloidalEnergySpace.sub_mem hu hv),positive_part_test_energy _⟩

/-- The weighted radial derivative and the angular term are orthogonal in the
energy space. Compact approximation accounts for both the axis and infinity. -/
theorem poloidal_radial_angular_orthogonal {u : PoloidalJet} (hu : u ∈ signedPoloidalTests) :
    inner ℝ (u 0) (u 2) = 0 := by
  apply closure_minimal _ (isClosed_eq ((continuous_apply (0 : Fin 3)).inner (continuous_apply (2 : Fin 3))) continuous_const) hu
  rintro v ⟨φ,hd,hk,hs,hv⟩
  change inner ℝ (v 0) (v 2) = 0
  have hform : inner ℝ (v 0) (v 2) = ∫ x, meridianD (1,0) φ x*φ x := by
    rw [L2.inner_def,←setIntegral_eq_integral_of_forall_compl_eq_zero (s := meridianHalf)
      (f := fun x => meridianD (1,0) φ x*φ x) (by
        intro x hx; simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))])]
    apply integral_congr_ae
    filter_upwards [hv 0,hv 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with x h₀ h₂ hx
    change v 0 x = Real.sqrt x.1*meridianD (1,0) φ x at h₀
    change v 2 x = φ x/Real.sqrt x.1 at h₂
    rw [Real.inner_apply,h₀,h₂]
    field_simp [Real.sqrt_ne_zero'.mpr (show 0 < x.1 from hx)]
  have H := meridian_flux_ibp hd.contDiffOn hd hk hs (1,0)
  have hc : (fun x => φ x*meridianD (1,0) φ x) = fun x => meridianD (1,0) φ x*φ x := funext (fun _ => mul_comm _ _)
  rw [hc] at H
  rw [hform]; linarith

/-- These two L² components include the square root of the cylindrical volume weight. -/
abbrev MeridianField := PiLp 2 (fun _ : Fin 2 => MeridianL2)

/-- The meridional curl of an azimuthal potential has radial component minus its
axial derivative and vertical component equal to its radial derivative plus its angular term. -/
def meridionalCurl (u : PoloidalJet) : MeridianField := WithLp.toLp 2 ![-u 1,u 0+u 2]

theorem meridionalCurl_energy {u : PoloidalJet} (hu : u ∈ signedPoloidalTests) :
    ‖meridionalCurl u‖^2 = ‖u 0‖^2+‖u 1‖^2+‖u 2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖-u 1‖^2+‖u 0+u 2‖^2 = _
  rw [norm_neg,norm_add_sq_real,poloidal_radial_angular_orthogonal hu]; ring

theorem meridionalCurl_controls_jet {u : PoloidalJet} (hu : u ∈ signedPoloidalTests) :
    ‖u‖ ≤ ‖meridionalCurl u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  have h := meridionalCurl_energy hu
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h]
  fin_cases i
  · change ‖u 0‖^2 ≤ _; linarith only [sq_nonneg ‖u 1‖,sq_nonneg ‖u 2‖]
  · change ‖u 1‖^2 ≤ _; linarith only [sq_nonneg ‖u 0‖,sq_nonneg ‖u 2‖]
  · change ‖u 2‖^2 ≤ _; linarith only [sq_nonneg ‖u 0‖,sq_nonneg ‖u 1‖]

/-- The meridional curl is a continuous linear operator on triples of weighted L² components. -/
def meridionalCurlMap : PoloidalJet →L[ℝ] MeridianField where
  toFun := meridionalCurl
  map_add' u v := by
    ext i : 1
    fin_cases i
    · change -(u 1+v 1) = -u 1+ -v 1; abel
    · change (u 0+v 0)+(u 2+v 2) = _; change _ = (u 0+u 2)+(v 0+v 2); abel
  map_smul' k v := by
    ext i : 1
    fin_cases i
    · change -(k • v 1) = k • (-v 1); rw [smul_neg]
    · change k • v 0 + k • v 2 = k • (v 0+v 2); rw [smul_add]
  cont := by
    change Continuous (fun u : PoloidalJet => WithLp.toLp 2 ![-u 1,u 0+u 2])
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => MeridianL2)).comp
    apply continuous_pi; intro i
    fin_cases i
    · exact (continuous_apply 1).neg
    · exact (continuous_apply 0).add (continuous_apply 2)

set_option maxHeartbeats 1200000 in
/-- Every meridional field in the closure of curls of compact test jets has a
unique potential in the signed energy space. Its positive part is an admissible test. -/
theorem recover_meridional_energy_potential (b : MeridianField)
    (hb : b ∈ closure (meridionalCurl '' (poloidalTestCore : Set PoloidalJet))) :
    ∃! u : poloidalEnergySpace, meridionalCurl u.val = b ∧ positivePoloidalJet u.val ∈ positivePoloidalTests := by
  let _ : CompleteSpace poloidalEnergySpace := poloidalTestCore.isClosed_topologicalClosure.completeSpace_coe
  let A := meridionalCurlMap.toLinearMap.comp poloidalEnergySpace.subtype
  obtain ⟨L,_,hL⟩ := exists_test_contraction A (LinearMap.id (R := ℝ) (M := poloidalEnergySpace))
    (fun u => meridionalCurl_controls_jet u.property)
  have hrec : meridionalCurl (L b).val = b := by
    have hclosed : IsClosed {y : MeridianField | meridionalCurlMap (L y).val = y} :=
      isClosed_eq (meridionalCurlMap.continuous.comp (continuous_subtype_val.comp L.continuous)) continuous_id
    apply closure_minimal _ hclosed hb
    rintro _ ⟨j,hj,rfl⟩
    let u : poloidalEnergySpace := ⟨j,poloidalTestCore.le_topologicalClosure hj⟩
    change meridionalCurl (L (A u)).val = meridionalCurl u.val
    rw [hL]; rfl
  refine ⟨L b,⟨hrec,positive_part_admissible (L b).property⟩,?_⟩
  intro v hv
  have he : A v = b := hv.1
  rw [←he,hL]; rfl

end Cowling.Weak
