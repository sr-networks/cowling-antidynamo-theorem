module

public import Cowling.ClassicalCylindricalVolume

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Multiplication by radius makes physical angular tests vanish on the axis. -/
def radiusProbe (ψ : CavityProbe) : CavityProbe :=
  ⟨fun p => p 0*ψ p,(EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff.mul ψ.contDiff,
    ψ.hasCompactSupport.mul_left,subset_univ _⟩

/-- A smooth positive-radius approximation gives admissible whole-plane tests
even when a vacuum component crosses the axis. -/
def regularRadiusProbe (n : ℕ) (ψ : CavityProbe) : CavityProbe :=
  ⟨fun p => smoothPositive n (p 0)*ψ p,by
    have hr := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff (n := ∞)
    exact (hr.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul hr))).mul ψ.contDiff,
    ψ.hasCompactSupport.mul_left,subset_univ _⟩

def radiusCurlTerm (e : E 2 → E 2) (ψ : CavityProbe) (p : E 2) : ℝ :=
  e p 0*(p 0*spatialPartial 1 ψ p)-e p 1*(p 0*spatialPartial 0 ψ p)

theorem regular_radius_pair (e : E 2 → E 2) (ψ : CavityProbe) (n : ℕ) (p : E 2) :
    inner ℝ (e p) (cavityRotation (gradient (regularRadiusProbe n ψ) p)) =
      truncationFactor n 2 (p 0)*radiusCurlTerm e ψ p-truncationFactor n 0 (p 0)*(e p 1*ψ p) := by
  let r := fun z : E 2 => smoothPositive n (z 0)
  have hd := (smoothPositive_hasDerivAt n (p 0)).comp_hasFDerivAt p (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).hasFDerivAt
  have h (i : Fin 2) : spatialPartial i r p = positiveSlope ((n:ℝ)*p 0)*(if (0 : Fin 2)=i then 1 else 0) := by
    change fderiv ℝ (smoothPositive n ∘ (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ)) p _ = _
    rw [hd.fderiv]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hr (i : Fin 2) : spatialPartial i (regularRadiusProbe n ψ) p = r p*spatialPartial i ψ p+
      ψ p*(positiveSlope ((n:ℝ)*p 0)*(if (0 : Fin 2)=i then 1 else 0)) :=
    (cartesian_partial_mul hd.differentiableAt (ψ.contDiff.differentiable (by simp) p) i).trans
      (by change r p*_+ψ p*spatialPartial i r p = _; rw [h])
  rw [cavity_rotation_apply,inner_eq_dot,dot,Fin.sum_univ_two]
  change e p 0*spatialPartial 1 (regularRadiusProbe n ψ) p+e p 1*(-spatialPartial 0 (regularRadiusProbe n ψ) p) = _
  rw [hr,hr]
  simp [r,smoothPositive,truncationFactor,radiusCurlTerm]
  ring

theorem radius_probe_pair (e : E 2 → E 2) (ψ : CavityProbe) (p : E 2) :
    inner ℝ (e p) (cavityRotation (gradient (radiusProbe ψ) p)) = radiusCurlTerm e ψ p-e p 1*ψ p := by
  have hr (i : Fin 2) : spatialPartial i (radiusProbe ψ) p = p 0*spatialPartial i ψ p+ψ p*(if (0 : Fin 2)=i then 1 else 0) := by
    change spatialPartial i (fun y : E 2 => y 0*ψ y) p = _
    have hd : DifferentiableAt ℝ (fun y : E 2 => y 0) p := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).differentiableAt
    rw [cartesian_partial_mul hd (ψ.contDiff.differentiable (by simp) p),meridian_coordinate_partial]
  rw [cavity_rotation_apply,inner_eq_dot,dot,Fin.sum_univ_two]
  change e p 0*spatialPartial 1 (radiusProbe ψ) p+e p 1*(-spatialPartial 0 (radiusProbe ψ) p) = _
  rw [hr,hr]
  simp [radiusCurlTerm]
  ring

theorem radius_factor_integral_limit {D : Set (E 2)} {g : E 2 → ℝ} (hi : IntegrableOn g D) (i : Fin 3) :
    Tendsto (fun n => ∫ p in D, truncationFactor n i (p 0)*g p) atTop (𝓝 (∫ p in D ∩ positiveMeridian, g p)) := by
  have hm n : Continuous (fun p : E 2 => truncationFactor n i (p 0)) :=
    (truncationFactor_continuous n i).comp (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous
  have hlim : Tendsto (fun n => ∫ p in D, truncationFactor n i (p 0)*g p) atTop
      (𝓝 (∫ p in D, positiveMeridian.indicator g p)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => truncationBound*|g p|)
      (fun n => (hm n).aestronglyMeasurable.mul hi.aestronglyMeasurable) (hi.abs.const_mul _)
    · intro n
      exact ae_of_all _ (fun p => by
        change ‖truncationFactor n i (p 0)*g p‖ ≤ _
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (truncationFactor_bound n i (p 0)) (abs_nonneg _))
    · apply ae_of_all
      intro p
      have h := (truncationFactor_limit i (p 0)).mul (tendsto_const_nhds (x := g p))
      change Tendsto (fun n => truncationFactor n i (p 0)*g p) atTop (𝓝 (positiveMeridian.indicator g p))
      by_cases hp : 0 < p 0
      · simpa [hp,indicator_of_mem (show p ∈ positiveMeridian from hp)] using h
      · simpa [hp,indicator_of_notMem (show p ∉ positiveMeridian from hp)] using h
  rwa [integral_indicator measurable_positive_meridian,Measure.restrict_restrict measurable_positive_meridian,inter_comm positiveMeridian D] at hlim

/-- A whole-plane distributional curl law restricts to the positive half
of a bounded cavity for every physical radius-weighted test. The vanishing
factor of radius removes a possible axis term without requiring a trace of
the square-integrable electric field there. -/
theorem signed_cavity_positive_radius {D : Set (E 2)} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {e : E 2 → E 2} (he : IntegrableOn e D) {s : E 2 → ℝ} (hs : IntegrableOn s D)
    (hcurl : ∀ φ : CavityProbe, (∫ p in D, inner ℝ (e p) (cavityRotation (gradient φ p))) = ∫ p in D, s p*φ p)
    (ψ : CavityProbe) : (∫ p in D ∩ positiveMeridian, inner ℝ (e p) (cavityRotation (gradient (radiusProbe ψ) p))) =
      ∫ p in D ∩ positiveMeridian, s p*radiusProbe ψ p := by
  let A := radiusCurlTerm e ψ
  let B := fun p => e p 1*ψ p
  let N := fun p => s p*radiusProbe ψ p
  let T := fun (n : ℕ) (i : Fin 3) (p : E 2) => truncationFactor n i (p 0)
  have hr := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous
  have hcomp (i : Fin 2) : IntegrableOn (fun p => e p i) D :=
    (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).integrable_comp he
  have hpart (i : Fin 2) : Continuous (spatialPartial i ψ) :=
    ((ψ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hA : IntegrableOn A D := (cavity_source_integrable hD hb (hcomp 0) (hr.mul (hpart 1))).sub
    (cavity_source_integrable hD hb (hcomp 1) (hr.mul (hpart 0)))
  have hB : IntegrableOn B D := cavity_source_integrable hD hb (hcomp 1) ψ.continuous
  have hN : IntegrableOn N D := cavity_source_integrable hD hb hs (radiusProbe ψ).continuous
  have hT (n i) : Continuous (T n i) := (truncationFactor_continuous n i).comp hr
  have hi {g : E 2 → ℝ} (hg : IntegrableOn g D) (n i) : IntegrableOn (fun p => T n i p*g p) D := by
    simpa only [mul_comm] using cavity_source_integrable hD hb hg (hT n i)
  have hid (n : ℕ) : (∫ p in D, T n 2 p*A p)-(∫ p in D, T n 0 p*B p) = ∫ p in D, T n 2 p*N p := by
    rw [←integral_sub (hi hA n 2) (hi hB n 0)]
    have h := hcurl (regularRadiusProbe n ψ)
    simp_rw [regular_radius_pair] at h
    apply h.trans
    apply setIntegral_congr_fun hD
    intro p _
    change s p*((p 0*Real.smoothTransition ((n:ℝ)*p 0))*ψ p) =
      Real.smoothTransition ((n:ℝ)*p 0)*(s p*(p 0*ψ p))
    ring
  have hl := (radius_factor_integral_limit hA 2).sub (radius_factor_integral_limit hB 0)
  have h := tendsto_nhds_unique (hl.congr hid) (radius_factor_integral_limit hN 2)
  simp_rw [radius_probe_pair]
  rw [integral_sub (hA.mono_set inter_subset_left) (hB.mono_set inter_subset_left)]
  exact h

end Cowling
