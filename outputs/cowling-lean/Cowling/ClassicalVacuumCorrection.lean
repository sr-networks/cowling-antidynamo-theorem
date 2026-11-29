module

public import Cowling.ClassicalAxisCurl
public import Cowling.ClassicalRevolvedFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The unweighted angular component is a smooth compact test on each signed
meridian, including at radius zero. -/
def azimuthalSliceProbe (θ : ℝ) (v : Test (E 3)) : CavityProbe :=
  ⟨fun p => azimuthComponent θ (v (angleEmbedding θ p)),by
    have h := v.contDiff.comp (angleEmbedding θ).contDiff
    exact (contDiff_const.mul ((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.comp h)).add
      (contDiff_const.mul ((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.comp h)),by
    exact (v.hasCompactSupport.comp_isClosedEmbedding (angle_embedding_isometry θ).isClosedEmbedding).comp_left
      (g := azimuthComponent θ) (by simp [azimuthComponent]),subset_univ _⟩

theorem radius_azimuthal_slice (θ : ℝ) (v : Test (E 3)) :
    radiusProbe (azimuthalSliceProbe θ v) = angularFaradayProbe θ v := by ext; rfl

theorem field_indicator_pair {Ω : Set (E 3)} (hΩ : MeasurableSet Ω) {F : E 3 → E 3}
    (hF : MemLp F 2 (volume.restrict Ω)) (V : E 3 → E 3) :
    (∫ x, inner ℝ ((realizedField (Ω.indicator F)) x) (V x)) = ∫ x in Ω, inner ℝ (F x) (V x) := by
  have h := realizedField_rep ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hF)
  rw [←integral_indicator hΩ]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
  by_cases hm : x ∈ Ω <;> simp [hm]

/-- A field and its weak planar curl on a bounded signed section rotate to
whole-space energy fields with the corresponding distributional curl whenever
the planar Green identity holds for tests crossing the boundary. -/
theorem signed_section_global_curl {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {s : E 2 → ℝ} (hsm : Measurable s) (hs₂ : MemLp s 2 (volume.restrict D))
    {e : E 2 → E 2} (hem : Measurable e) (he : MemLp e 2 (volume.restrict D))
    (hplanar : ∀ φ : CavityProbe, (∫ p in D, inner ℝ (e p) (cavityRotation (gradient φ p))) = ∫ p in D, s p*φ p) :
    let Ω := revolvedDomain (D ∩ positiveMeridian)
    let Efield := Ω.indicator (fun x => -revolvedElectric e x)
    let H := Ω.indicator (revolvedSource s)
    MemLp Efield 2 volume ∧ MemLp H 2 volume ∧ HasGlobalCurl (realizedField Efield) (realizedField H) := by
  let Dp := D ∩ positiveMeridian
  let Ω := revolvedDomain Dp
  have hDp : MeasurableSet Dp := hD.inter measurable_positive_meridian
  have hΩ : MeasurableSet Ω := physical_meridian_continuous.measurable hDp
  have hbp : Bornology.IsBounded Dp := hb.subset inter_subset_left
  have hp : Dp ⊆ positiveMeridian := inter_subset_right
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top⟩
  have hs : IntegrableOn s D := hs₂.integrable (by norm_num)
  have hei : IntegrableOn e D := he.integrable (by norm_num)
  have hμ := Measure.restrict_mono (show Dp ⊆ D from inter_subset_left) (le_refl volume)
  have hE := revolved_electric_memLp hDp hbp hp hem (he.mono_measure hμ)
  have hS := revolved_source_memLp hDp hbp hp hsm (hs₂.mono_measure hμ)
  refine ⟨(memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hE.neg,
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hS,?_⟩
  intro v
  have hprobe (θ : ℝ) : (∫ p in Dp, inner ℝ (e p) (cavityRotation (gradient (angularFaradayProbe θ v) p)))+
      (0 : ℝ) = ∫ p in Dp, s p*angularFaradayProbe θ v p := by
    simpa only [radius_azimuthal_slice,add_zero] using signed_cavity_positive_radius hD hb (he.integrable (by norm_num))
      hs hplanar (azimuthalSliceProbe θ v)
  have h := (revolved_volume_pairs hDp hp hsm hem v).trans
    (integrated_angular_faraday hDp hbp (hs.mono_set inter_subset_left)
      (hei.mono_set inter_subset_left) v hprobe).2
  simp only [integral_zero] at h
  change (∫ x, inner ℝ ((realizedField (Ω.indicator (fun y => -revolvedElectric e y))) x) (curl3 v x)) = _
  rw [field_indicator_pair hΩ (F := fun x => -revolvedElectric e x) hE.neg,field_indicator_pair hΩ hS]
  simp_rw [inner_neg_left,integral_neg]
  linarith

/-- A signed planar cavity can be rotated even if it meets the axis.
A bounded zero-mean source has a three-dimensional electric correction
supported in the rotated positive half. The global distributional curl
contains the prescribed source and no surface or axis term. -/
theorem revolved_vacuum_correction {D : Set (E 2)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : IsConnected D) (hw : Weak.SmoothBoundary D) {s : E 2 → ℝ} (hsm : Measurable s)
    (hs : IntegrableOn s D) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ᵐ p ∂volume.restrict D, |s p| ≤ M)
    (hz : (∫ p in D, s p) = 0) :
    let Ω := revolvedDomain (D ∩ positiveMeridian)
    ∃ P : Field, (∀ᵐ x ∂volume, x ∉ Ω → P x = 0) ∧
      MemLp (Ω.indicator (revolvedSource s)) 2 volume ∧ HasGlobalCurl P (realizedField (Ω.indicator (revolvedSource s))) := by
  let Ω := revolvedDomain (D ∩ positiveMeridian)
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top⟩
  have hs₂ : MemLp s 2 (volume.restrict D) := MemLp.of_bound hsm.aestronglyMeasurable M hm
  obtain ⟨_,_,solve⟩ := smooth_cavity_curl_correction ho hb hc hw
  obtain ⟨W,hW,_,_,hpair⟩ := solve s M hM hs hm hz
  let e := hW.toLp W
  have hem : Measurable (fun p => e p) := (Lp.stronglyMeasurable e).measurable
  have he := (Lp.memLp e).restrict D
  have hplanar (φ : CavityProbe) : (∫ p in D, inner ℝ (e p) (cavityRotation (gradient φ p))) = ∫ p in D, s p*φ p := by
    apply Eq.trans _ (hpair φ).1
    exact integral_congr_ae ((ae_restrict_of_ae (s := D) hW.coeFn_toLp).mono
      (fun p h => congrArg (fun a => inner ℝ a (cavityRotation (gradient φ p))) h))
  obtain ⟨hE,hS,hc⟩ := signed_section_global_curl ho.measurableSet hb hsm hs₂ hem he hplanar
  exact ⟨realizedField (Ω.indicator (fun x => -revolvedElectric e x)),
    (realizedField_rep hE).mono (fun x hx h => hx.trans (indicator_of_notMem h _)),hS,hc⟩

end Cowling
