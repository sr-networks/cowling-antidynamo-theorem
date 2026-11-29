module

public import Cowling.ClassicalCavityElectric
public import Cowling.ClassicalCavityPeriod

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- The planar curl uses radius as the first coordinate and height as the second. -/
def cavityPlanarCurl (e : E 2 → E 2) (p : E 2) : ℝ :=
  spatialPartial 0 (fun x => e x 1) p - spatialPartial 1 (fun x => e x 0) p

/-- This integrand pairs a meridional electric field with the oriented wall tangent. -/
def cavityLine (e : E 2 → E 2) (γ : ℝ → E 2) (s : ℝ) : ℝ :=
  e (γ s) 0 * deriv (fun r => γ r 0) s + e (γ s) 1 * deriv (fun r => γ r 1) s

/-- A family represents the oriented boundary as an integration current when
its line integrals evaluate the boundary of the planar domain on every
continuously differentiable one-form. This condition depends only on geometry. -/
def RepresentsCavityBoundary {n : ℕ} (D : Set (E 2)) (γ : Fin n → ℝ → E 2) : Prop :=
  ∀ e : E 2 → E 2, ContDiff ℝ 1 e →
    (∀ k, IntegrableOn (cavityLine e (γ k)) (Icc (0:ℝ) 1)) ∧
    (∫ x in D, cavityPlanarCurl e x) = ∑ k, ∫ s in Icc (0:ℝ) 1, cavityLine e (γ k) s

theorem cavity_planar_curl_continuous {e : E 2 → E 2} (he : ContDiff ℝ 1 e) :
    Continuous (cavityPlanarCurl e) := by
  have h (i : Fin 2) := (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).contDiff.comp he
  exact (((h 1).continuous_fderiv (by decide)).clm_apply continuous_const).sub
    (((h 0).continuous_fderiv (by decide)).clm_apply continuous_const)

theorem cavity_planar_curl_product {e : E 2 → E 2} (he : ContDiff ℝ 1 e) (φ : CavityProbe) (x : E 2) :
    cavityPlanarCurl (fun y => φ y • e y) x =
      cavityPlanarCurl e x*φ x - inner ℝ (e x) (cavityRotation (gradient φ x)) := by
  have hd (i : Fin 2) : DifferentiableAt ℝ (fun y => e y i) x :=
    (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).differentiableAt.comp x (he.differentiable (by decide) x)
  have hf := φ.contDiff.differentiable (by simp) x
  change spatialPartial 0 (fun y => φ y * e y 1) x - spatialPartial 1 (fun y => φ y * e y 0) x = _
  rw [cartesian_partial_mul hf (hd 1),cartesian_partial_mul hf (hd 0)]
  simp [cavityPlanarCurl,cavity_rotation_apply,inner_eq_dot,dot,Fin.sum_univ_two,gradient]
  ring

theorem cavity_line_product (e : E 2 → E 2) (φ : CavityProbe) (γ : ℝ → E 2) (s : ℝ) :
    cavityLine (fun y => φ y • e y) γ s = φ (γ s)*cavityLine e γ s := by
  simp [cavityLine,mul_add,mul_assoc]

/-- The test identity gives both the prescribed interior curl and the signed
tangential wall trace. It keeps the full boundary term for probes with
nonconstant boundary values. -/
def HasCavityElectricTrace {n : ℕ} (D : Set (E 2)) (γ : Fin n → ℝ → E 2)
    (s : E 2 → ℝ) (e wall : E 2 → E 2) : Prop :=
  MemLp e 2 (volume.restrict D) ∧ ∀ φ : CavityProbe,
    (∫ x in D, inner ℝ (e x) (cavityRotation (gradient φ x))) +
      (∑ k, ∫ u in Icc (0:ℝ) 1, φ (γ k u)*cavityLine wall (γ k) u) = ∫ x in D, s x*φ x

/-- A bounded source and a smooth wall lift whose circulation equals the
integral of the source determine a square-integrable electric field in every
bounded connected smooth cavity with its oriented boundary current. -/
theorem cavity_electric_of_circulation {D : Set (E 2)} (ho : IsOpen D) (hbd : Bornology.IsBounded D)
    (hc : IsConnected D) (hw : Weak.SmoothBoundary D) {n : ℕ} {γ : Fin n → ℝ → E 2}
    (hγ : RepresentsCavityBoundary D γ) {s : E 2 → ℝ} (hs : IntegrableOn s D)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂volume.restrict D, |s x| ≤ M)
    {wall : E 2 → E 2} (he : ContDiff ℝ 1 wall)
    (hperiod : (∫ x in D, s x) = ∑ k, ∫ u in Icc (0:ℝ) 1, cavityLine wall (γ k) u) :
    ∃ e : E 2 → E 2, HasCavityElectricTrace D γ s e wall := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hbd.measure_lt_top⟩
  let f := fun x => s x-cavityPlanarCurl wall x
  have hcurl := cavity_planar_curl_continuous he
  have hi := cavity_continuous_integrable hbd hcurl
  obtain ⟨K,hK⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn hcurl.continuousOn
  have hf : IntegrableOn f D := hs.sub hi
  have hbound : ∀ᵐ x ∂μ, |f x| ≤ M+|K| := by
    filter_upwards [hb,ae_restrict_mem ho.measurableSet] with x hx hD
    exact (abs_sub _ _).trans (add_le_add hx ((hK x (subset_closure hD)).trans (le_abs_self K)))
  have hzero : (∫ x in D, f x) = 0 := by
    dsimp [f]
    rw [integral_sub hs hi,hperiod,(hγ wall he).2,sub_self]
  obtain ⟨_,_,h⟩ := smooth_cavity_curl_correction ho hbd hc hw
  obtain ⟨W,hW,_,_,hprobe⟩ := h f (M+|K|) (add_nonneg hM (abs_nonneg _)) hf hbound hzero
  have hWr : MemLp W 2 μ := hW.restrict D
  obtain ⟨K',hK'⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn he.continuous.continuousOn
  have hwall : MemLp wall 2 μ := MemLp.of_bound he.continuous.aestronglyMeasurable K'
    (ae_restrict_of_forall_mem ho.measurableSet (fun x hx => hK' x (subset_closure hx)))
  refine ⟨fun x => wall x+W x,hwall.add hWr,?_⟩
  intro φ
  let P := fun x => cavityRotation (gradient φ x)
  have hP : Continuous P := cavityRotation.continuous.comp
    (cartesian_gradient_continuous (φ.contDiff.of_le (by simp)))
  have hPG := cavity_gradient_memLp ho.measurableSet hbd φ
  have hlp : MemLp P 2 μ := hPG.mono hP.aestronglyMeasurable
    (ae_of_all _ (fun x => (cavity_rotation_norm (gradient φ x)).le))
  have hwp : IntegrableOn (fun x => inner ℝ (W x) (P x)) D := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hWr.toLp _) (hlp.toLp _)).congr
    filter_upwards [hWr.coeFn_toLp,hlp.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hap : IntegrableOn (fun x => inner ℝ (wall x) (P x)) D :=
    cavity_continuous_integrable hbd (he.continuous.inner hP)
  have hip := cavity_source_integrable ho.measurableSet hbd hi φ.continuous
  have hsp := cavity_source_integrable ho.measurableSet hbd hs φ.continuous
  have green := (hγ (fun x => φ x • wall x) ((φ.contDiff.of_le (by simp)).smul he)).2
  simp_rw [cavity_planar_curl_product he φ,cavity_line_product] at green
  rw [integral_sub hip hap] at green
  have hres := (hprobe φ).1
  dsimp only [f] at hres
  simp_rw [sub_mul] at hres
  rw [integral_sub hsp hip] at hres
  simp only [inner_add_left]
  rw [integral_add hap hwp]
  linarith only [green,hres]

end Cowling
