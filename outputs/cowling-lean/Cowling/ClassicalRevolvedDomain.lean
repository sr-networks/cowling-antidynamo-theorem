module

public import Cowling.ClassicalCylindricalVolume

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- Rotating a meridional section gives the physical region projecting onto it. -/
def revolvedDomain (D : Set (E 2)) : Set (E 3) := physicalMeridian ⁻¹' D

theorem cylindrical_domain_volume {D : Set (E 2)} (hD : MeasurableSet D) (hp : D ⊆ positiveMeridian) :
    MeasurePreserving revolvePoint (cylindricalVolume D) (volume.restrict (revolvedDomain D)) := by
  have hΩ : MeasurableSet (revolvedDomain D) := physical_meridian_continuous.measurable hD
  have h := cylindrical_full_volume.restrict_preimage hΩ
  have hs : (revolvePoint ⁻¹' revolvedDomain D) =ᵐ[cylindricalVolume positiveMeridian]
      (D ×ˢ (univ : Set ℝ)) := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem measurable_positive_meridian)] with w hw
    change (physicalMeridian (revolvePoint w) ∈ D) = (w.1 ∈ D ∧ w.2 ∈ univ)
    rw [physical_meridian_revolve w (show 0 < w.1 0 from hw).le]
    simp
  rw [Measure.restrict_congr_set hs,cylindricalVolume,restrict_withDensity (hD.prod MeasurableSet.univ),
    ←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict hD,inter_eq_left.mpr hp] at h
  exact h

theorem cylindrical_domain_integral {D : Set (E 2)} (hD : MeasurableSet D) (hp : D ⊆ positiveMeridian)
    {F : E 3 → ℝ} (hF : Measurable F) :
    (∫ x in revolvedDomain D, F x) =
      ∫ w, w.1 0*F (revolvePoint w) ∂(volume.restrict D).prod azimuthMeasure := by
  have h := cylindrical_domain_volume hD hp
  rw [←h.map_eq,integral_map h.measurable.aemeasurable hF.aestronglyMeasurable,cylindricalVolume,
    integral_withDensity_eq_integral_toReal_smul radius_weight_measurable (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem hD)] with w hw
  rw [ENNReal.toReal_ofReal (show 0 < w.1 0 from hp hw).le,smul_eq_mul]

theorem cylindrical_domain_integrable {D : Set (E 2)} (hD : MeasurableSet D) (hp : D ⊆ positiveMeridian)
    {F : E 3 → ℝ} (hF : Measurable F) :
    IntegrableOn F (revolvedDomain D) ↔
      Integrable (fun w => w.1 0*F (revolvePoint w)) ((volume.restrict D).prod azimuthMeasure) := by
  have h := cylindrical_domain_volume hD hp
  rw [IntegrableOn,←h.map_eq,integrable_map_measure hF.aestronglyMeasurable h.measurable.aemeasurable,
    cylindricalVolume,integrable_withDensity_iff_integrable_smul' radius_weight_measurable (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := azimuthMeasure)).ae (ae_restrict_mem hD)] with w hw
  rw [ENNReal.toReal_ofReal (show 0 < w.1 0 from hp hw).le,smul_eq_mul]
  rfl

/-- The meridional electric lift puts the radial component along the physical
radial direction and keeps the axial component. -/
def revolvedElectric (e : E 2 → E 2) (x : E 3) : E 3 :=
  let p := physicalMeridian x
  !₂[x 0/p 0*e p 0,x 1/p 0*e p 0,e p 1]

/-- The magnetic source points along the angular unit vector. -/
def revolvedSource (s : E 2 → ℝ) (x : E 3) : E 3 :=
  let p := physicalMeridian x
  !₂[-x 1/p 0*s p,x 0/p 0*s p,0]

theorem revolved_electric_measurable {e : E 2 → E 2} (he : Measurable e) : Measurable (revolvedElectric e) := by
  have h := he.comp physical_meridian_continuous.measurable
  have hr : Measurable (fun x => physicalMeridian x 0) :=
    (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.measurable.comp physical_meridian_continuous.measurable
  have hc (i : Fin 2) : Measurable (fun x => e (physicalMeridian x) i) :=
    (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).continuous.measurable.comp h
  apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact (((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).continuous.measurable.div hr).mul (hc 0))
  · exact (((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).continuous.measurable.div hr).mul (hc 0))
  · exact hc 1

theorem revolved_source_measurable {s : E 2 → ℝ} (hs : Measurable s) : Measurable (revolvedSource s) := by
  have h : Measurable (fun x => s (physicalMeridian x)) := hs.comp physical_meridian_continuous.measurable
  have hr : Measurable (fun x => physicalMeridian x 0) :=
    (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.measurable.comp physical_meridian_continuous.measurable
  apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact (((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).continuous.measurable.neg.div hr).mul h)
  · exact (((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).continuous.measurable.div hr).mul h)
  · exact measurable_const

theorem revolved_electric_at (e : E 2 → E 2) (p : E 2) (θ : ℝ) (hp : 0 < p 0) :
    revolvedElectric e (angleEmbedding θ p) = angleEmbedding θ (e p) := by
  have h := physical_meridian_revolve (p,θ) hp.le
  change physicalMeridian (angleEmbedding θ p) = p at h
  simp only [revolvedElectric,h]
  rw [angle_embedding_apply,angle_embedding_apply]
  ext i
  fin_cases i <;> simp [hp.ne',mul_comm]

theorem revolved_source_at (s : E 2 → ℝ) (p : E 2) (θ : ℝ) (hp : 0 < p 0) :
    revolvedSource s (angleEmbedding θ p) = !₂[-Real.sin θ*s p,Real.cos θ*s p,0] := by
  have h := physical_meridian_revolve (p,θ) hp.le
  change physicalMeridian (angleEmbedding θ p) = p at h
  simp only [revolvedSource,h]
  rw [angle_embedding_apply]
  ext i
  fin_cases i <;> simp [hp.ne']
  field_simp [hp.ne']

theorem revolved_source_pair (s : E 2 → ℝ) (p : E 2) (θ : ℝ) (hp : 0 < p 0) (v : Test (E 3)) :
    p 0*inner ℝ (revolvedSource s (angleEmbedding θ p)) (v (angleEmbedding θ p)) =
      s p*angularFaradayProbe θ v p := by
  rw [revolved_source_at s p θ hp,inner_eq_dot,dot,Fin.sum_univ_three]
  change p 0*((-Real.sin θ*s p)*_+(Real.cos θ*s p)*_+0*_) =
    s p*(p 0*(-Real.sin θ*(v (angleEmbedding θ p) 0)+Real.cos θ*(v (angleEmbedding θ p) 1)))
  ring

end Cowling
