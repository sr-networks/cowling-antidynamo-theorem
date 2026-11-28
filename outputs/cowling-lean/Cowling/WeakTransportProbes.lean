module

public import Cowling.WeakDriftEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

def poloidalTestVector (p : PoloidalJet) (x : E 3) : E 3 :=
  let y := radiusHeight x
  (p 2 y/Real.sqrt y.1) • rotationGenerator x

/-- One and two applications of the pivot multiplier give the first and second
powers of the weight in physical space. Each probe vanishes in every vacuum. -/
theorem weighted_poloidal_probes {G : Set (E 3)} (geo : Geometry G) (w : PoloidalDiffusionScale) (p : PoloidalJet) :
    let F := conductorProbeLift geo.isOpen.measurableSet
    let S := w.pivotMap G
    let q := poloidalRestriction geo p
    ∀ᵐ x ∂volume, let W := w.value (squareCoordinates x)
      F q x = G.indicator (poloidalTestVector p) x ∧
        F (S q) x = W • F q x ∧ F (S (S q)) x = W^2 • F q x := by
  let F := conductorProbeLift geo.isOpen.measurableSet
  let S := w.pivotMap G
  let q := poloidalRestriction geo p
  have hw (v : ConductorPivot G) := conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae (w.pivotMap_ae v))
  have hval := (poloidalRestriction_ae geo p).trans (ae_restrict_of_ae (poloidalCoefficient_ae p))
  filter_upwards [conductorProbe_ae geo.isOpen.measurableSet q,conductorProbe_ae geo.isOpen.measurableSet (S q),
    conductorProbe_ae geo.isOpen.measurableSet (S (S q)),(ae_restrict_iff' geo.isOpen.measurableSet).mp hval,
    (ae_restrict_iff' geo.isOpen.measurableSet).mp (hw q),(ae_restrict_iff' geo.isOpen.measurableSet).mp (hw (S q))]
    with x h₀ h₁ h₂ hv hw₁ hw₂
  change F q x = _ at h₀; change F (S q) x = _ at h₁; change F (S (S q)) x = _ at h₂
  change F q x = _ ∧ F (S q) x = _ ∧ F (S (S q)) x = _
  rw [h₀,h₁,h₂]
  by_cases hx : x ∈ G
  · simp only [conductorProbeFun,indicator_of_mem hx]
    have he : q (squareCoordinates x) = p 2 (radiusHeight x)/Real.sqrt (radiusHeight x).1 := hv hx
    have he₁ : S q (squareCoordinates x) = _ := hw₁ hx
    have he₂ : S (S q) (squareCoordinates x) = _ := hw₂ hx
    rw [he₂,he₁,he,poloidalTestVector]
    simp only [smul_smul,pow_two,mul_assoc,and_self]
  · simp [conductorProbeFun,hx]

theorem poloidal_test_inner (p H : PoloidalJet) (x : E 3) (w : ℝ) (hr : 0 < (radiusHeight x).1) :
    inner ℝ (w • poloidalTestVector p x) (w • poloidalTestVector H x) =
      w^2*(radiusHeight x).1*p 2 (radiusHeight x)*H 2 (radiusHeight x) := by
  let r := (radiusHeight x).1
  have hρ : rhoSquared3 x = r^2 := (Real.sq_sqrt (rhoSquared3_nonneg _)).symm
  simp only [poloidalTestVector,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,rotationGenerator_norm_sq,hρ]
  change w*(H 2 (radiusHeight x)/Real.sqrt r*(w*(p 2 (radiusHeight x)/Real.sqrt r*r^2))) = w^2*r*p 2 (radiusHeight x)*H 2 (radiusHeight x)
  set z := Real.sqrt r
  have hz : z ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [show r = z^2 from (Real.sq_sqrt hr.le).symm]
  field_simp [hz]

/-- The weighted azimuthal probe cancels the diffusivity exactly. The two
remaining physical velocity terms contain all of the meridional advection. -/
theorem poloidal_test_emf (c : Coefficients) (t : ℝ) (x v j : E 3) (p u : PoloidalJet)
    (w d s : ℝ) (hr : 0 < (radiusHeight x).1) (hd : c.eta (t,x)*w^2 = d)
    (hm : horizontalMoment x v = -(radiusHeight x).1*u 1 (radiusHeight x)/Real.sqrt (radiusHeight x).1)
    (hz : v 2 = (u 0 (radiusHeight x)+u 2 (radiusHeight x))/Real.sqrt (radiusHeight x).1) :
    let y := radiusHeight x
    let F := poloidalTestVector p x
    s*inner ℝ (w^2 • F) (cross3 (c.velocity t x) v-c.eta (t,x) • j)+
      d*s*inner ℝ j F =
      -w^2*p 2 y*(c.vz (t,x)*(s*u 1 y)+c.a (t,x)*y.1*(s*u 0 y+s*u 2 y)) := by
  let y := radiusHeight x
  let r := y.1
  have hρ : rhoSquared3 x = r^2 := (Real.sq_sqrt (rhoSquared3_nonneg x)).symm
  have hcross : inner ℝ (rotationGenerator x) (cross3 (c.velocity t x) v) =
      c.vz (t,x)*horizontalMoment x v-c.a (t,x)*rhoSquared3 x*v 2 := by
    simp [inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator,cross3,Coefficients.velocity,horizontalMoment,rhoSquared3]
    ring
  simp only [poloidalTestVector,real_inner_smul_left,real_inner_smul_right,inner_sub_right,hcross,hm,hz,hρ,←hd,
    real_inner_comm j (rotationGenerator x)]
  change s*(w^2*(p 2 y/Real.sqrt r*(c.vz (t,x)*(-r*u 1 y/Real.sqrt r)-c.a (t,x)*r^2*((u 0 y+u 2 y)/Real.sqrt r)))-
    c.eta (t,x)*(w^2*(p 2 y/Real.sqrt r*inner ℝ j (rotationGenerator x))))+
    c.eta (t,x)*w^2*s*(p 2 y/Real.sqrt r*inner ℝ j (rotationGenerator x)) =
    -w^2*p 2 y*(c.vz (t,x)*(s*u 1 y)+c.a (t,x)*r*(s*u 0 y+s*u 2 y))
  set z := Real.sqrt r
  have hz' : z ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [show r = z^2 from (Real.sq_sqrt hr.le).symm]
  field_simp [hz']; ring

end Cowling.Weak
