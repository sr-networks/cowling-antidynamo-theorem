module

public import Cowling.ClassicalCylindricalTests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- The meridional coordinate pair is ordered by radius and then height. -/
def planarCoordinates : E 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ => ℝ))

theorem planar_coordinates_volume : MeasurePreserving planarCoordinates volume volume :=
  (volume_preserving_piFinTwo _).comp (PiLp.volume_preserving_ofLp (Fin 2))

def positiveMeridian : Set (E 2) := {p | 0 < p 0}

theorem measurable_positive_meridian : MeasurableSet positiveMeridian :=
  (isOpen_lt continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous).measurableSet

theorem positive_meridian_volume : MeasurePreserving planarCoordinates (volume.restrict positiveMeridian)
    (volume.restrict meridianHalf) :=
  planar_coordinates_volume.restrict_preimage isOpen_meridianHalf.measurableSet

/-- The angular integration covers a full turn. -/
abbrev azimuthMeasure : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)

def revolvePoint (w : E 2 × ℝ) : E 3 := angleEmbedding w.2 w.1

theorem revolve_point_continuous : Continuous revolvePoint := by
  change Continuous (fun w : E 2 × ℝ => angleEmbedding w.2 w.1)
  simp_rw [angle_embedding_apply]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- The meridional projection uses the nonnegative physical radius. -/
def physicalMeridian (x : E 3) : E 2 := !₂[(radiusHeight x).1,x 2]

theorem physical_meridian_continuous : Continuous physicalMeridian := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact radiusHeight_continuous.fst
  · exact (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).continuous

theorem physical_meridian_revolve (w : E 2 × ℝ) (hp : 0 ≤ w.1 0) : physicalMeridian (revolvePoint w) = w.1 := by
  obtain ⟨p,θ⟩ := w
  have he : (p 0*Real.cos θ)^2+(p 0*Real.sin θ)^2 = (p 0)^2 := by
    linear_combination (p 0)^2*(Real.sin_sq_add_cos_sq θ)
  ext i
  fin_cases i
  · change Real.sqrt (rhoSquared3 (angleEmbedding θ p)) = p 0
    simp [angle_embedding_apply,rhoSquared3,he,Real.sqrt_sq hp]
  · change angleEmbedding θ p 2 = p 1
    rw [angle_embedding_apply]; rfl

/-- The density in cylindrical coordinates is the radius, with respect to
planar area and the ordinary angle measure. -/
def cylindricalVolume (D : Set (E 2)) : Measure (E 2 × ℝ) :=
  ((volume.restrict D).prod azimuthMeasure).withDensity (fun w => ENNReal.ofReal (w.1 0))

theorem radius_weight_measurable : Measurable (fun w : E 2 × ℝ => ENNReal.ofReal (w.1 0)) :=
  ENNReal.measurable_ofReal.comp ((EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.measurable.comp measurable_fst)

/-- The cylindrical change of variables retains the angular dependence of any
measurable integrand. In particular it applies to arbitrary Cartesian tests. -/
theorem cylindrical_full_volume : MeasurePreserving revolvePoint (cylindricalVolume positiveMeridian) volume := by
  refine ⟨revolve_point_continuous.measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  let J := fun w : E 2 × ℝ => ENNReal.ofReal (w.1 0)*F (revolvePoint w)
  have hJ : Measurable J := radius_weight_measurable.mul (hF.comp revolve_point_continuous.measurable)
  have hm : Measurable (fun w : E 2 × ℝ => F (revolvePoint w)) := hF.comp revolve_point_continuous.measurable
  rw [lintegral_map hF revolve_point_continuous.measurable,cylindricalVolume,
    lintegral_withDensity_eq_lintegral_mul _ radius_weight_measurable hm]
  change (∫⁻ w, J w ∂(volume.restrict positiveMeridian).prod azimuthMeasure) = _
  rw [lintegral_prod _ hJ.aemeasurable]
  let H := fun q : ℝ × ℝ => ∫⁻ θ, J (planarCoordinates.symm q,θ) ∂azimuthMeasure
  have hH : Measurable H := Measurable.lintegral_prod_right'
    (hJ.comp ((planarCoordinates.symm.measurable.comp measurable_fst).prodMk measurable_snd))
  have hpair := positive_meridian_volume.lintegral_comp hH
  have heq : (fun p => H (planarCoordinates p)) = fun p => ∫⁻ θ, J (p,θ) ∂azimuthMeasure := by
    funext p; simp only [H,MeasurableEquiv.symm_apply_apply]
  rw [←heq,hpair]
  have hhalf : meridianHalf = Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [meridianHalf]
  rw [hhalf,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ,lintegral_prod_symm _ hH.aemeasurable]
  let Q := fun w : ℝ × (ℝ × ℝ) => F (!₂[w.2.1,w.2.2,w.1])
  have hQ : Measurable Q := hF.comp (by fun_prop)
  have hcart : (fun x : E 3 => Q (x 2,(x 0,x 1))) = F := by
    funext x
    apply congrArg F
    ext i; fin_cases i <;> rfl
  rw [←hcart,heightCartesian_volume.lintegral_comp hQ,Measure.volume_eq_prod,lintegral_prod _ hQ.aemeasurable]
  apply lintegral_congr
  intro z
  rw [←lintegral_comp_polarCoord_symm]
  change (∫⁻ r in Ioi (0:ℝ), H (r,z)) =
    ∫⁻ b in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal b.1*Q (z,polarCoord.symm b)
  have hpolar : Measurable (fun b : ℝ × ℝ => ENNReal.ofReal b.1*Q (z,polarCoord.symm b)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hQ.comp (measurable_const.prodMk continuous_polarCoord_symm.measurable))
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod _ hpolar.aemeasurable]
  apply lintegral_congr
  intro r
  apply lintegral_congr
  intro θ
  change ENNReal.ofReal r*F (angleEmbedding θ (!₂[r,z])) = _
  rw [angle_embedding_apply]
  rfl

end Cowling
