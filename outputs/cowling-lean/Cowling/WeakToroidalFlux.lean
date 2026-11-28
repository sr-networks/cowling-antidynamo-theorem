module

public import Cowling.WeakToroidalMass
public import Cowling.WeakCavity

@[expose] public section

/-! The meridional pivot carries the capacity of each toroidal cavity as an atom.
The flux increment bounds below apply directly to the original global Faraday solution.
The time-interval damping theorem states its additional scalar balance hypothesis. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cowling.Weak

/-- The radial factor in toroidal scalar energy is the inverse radius. -/
def toroidalMeridianMeasure (D : Set (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (volume.restrict D).withDensity (fun p => ENNReal.ofReal (p.1⁻¹))

/-- The bulk and all cavity degrees of freedom share one positive measure. -/
def toroidalPivotMeasure {n : ℕ} (D : Set (ℝ × ℝ)) (h : Fin n → ℝ) :
    Measure ((ℝ × ℝ) ⊕ Fin n) :=
  (toroidalMeridianMeasure D).map Sum.inl +
    ∑ j, ENNReal.ofReal (h j) • Measure.dirac (Sum.inr j)

/-- In the physical pivot the entropy integral splits into a bulk term and the
entire capacity-weighted cavity sum, including the case of zero cavities. -/
theorem toroidal_pivot_integral {n : ℕ} (D : Set (ℝ × ℝ)) (h : Fin n → ℝ)
    (hh : ∀ j, 0 ≤ h j) {f : (ℝ × ℝ) ⊕ Fin n → ℝ} (hm : StronglyMeasurable f)
    (hi : Integrable f (toroidalPivotMeasure D h)) :
    (∫ x, f x ∂toroidalPivotMeasure D h) =
      (∫ p, f (.inl p) ∂toroidalMeridianMeasure D) + ∑ j, h j * f (.inr j) := by
  unfold toroidalPivotMeasure at hi ⊢
  obtain ⟨h1,h2⟩ := integrable_add_measure.mp hi
  rw [integral_add_measure h1 h2, integral_map measurable_inl.aemeasurable h1.aestronglyMeasurable,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp h2)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_measure, integral_dirac' _ _ hm, ENNReal.toReal_ofReal (hh j), smul_eq_mul]

/-- The normalized cavity moment is defined for every finite-energy field. When the
vacuum field has a constant toroidal amplitude, its normalized moment is that amplitude. -/
def normalizedCavityMoment (D : Set (E 3)) (B : Field) := cavityMoment D B / cavityCapacity D

theorem normalizedCavityMoment_of_component {D : Set (E 3)} {B : Field} {A : ℝ}
    (hc : 0 < cavityCapacity D) (ha : HasToroidalComponent D B A) :
    normalizedCavityMoment D B = A := by
  unfold normalizedCavityMoment
  rw [cavityMoment_of_component ha, mul_div_cancel_right₀ _ hc.ne']

/-- For every weak solution, the change of regularized unsigned cavity storage lies
between the physical signed flux increment multiplied by its two endpoint test values.
No time derivative of a cavity trace is required. -/
theorem weak_cavity_entropy_flux {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) (hb : Bornology.IsBounded D) (ha : ∀ x ∈ D, rhoSquared3 x ≠ 0)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ F K : Field, CurlGraph G F K ∧ SelectsCavity G D F ∧
      ∀ (s t ε R : ℝ), 0 ≤ s → s ≤ t → 0 < ε → 0 ≤ R →
        let C := fun τ => normalizedCavityMoment D (B τ)
        let flux := (∫ τ in Ioc s t, emfPair G c B J K τ) -
          (conductorPair G (B t) F - conductorPair G (B s) F)
        let stored := R*cavityCapacity D*(massDensity ε (C t) - massDensity ε (C s))
        R*massSlope ε (C s)*flux ≤ stored ∧ stored ≤ R*massSlope ε (C t)*flux := by
  obtain ⟨F,K,hk,hf⟩ := exists_cavity_graph_test geo hD hb ha
  refine ⟨F,K,hk,hf,?_⟩
  intro s t ε R hs hst he hR
  let C := fun τ => normalizedCavityMoment D (B τ)
  have hc := (cavity_mode_memLp geo hD hb ha).2
  have hscale (τ) : cavityCapacity D*C τ = cavityMoment D (B τ) := by
    dsimp [C,normalizedCavityMoment]; field_simp
  have hflux := cavity_moment_faraday geo hD sol hk hf hs hst
  dsimp only
  rw [← hflux, ← hscale s, ← hscale t]
  change R*massSlope ε (C s)*_ ≤ _ ∧ _ ≤ R*massSlope ε (C t)*_
  have hW := mul_nonneg hR hc.le
  constructor
  · nlinarith only [mul_nonneg hW (massDensity_remainder he (C s) (C t)).1]
  · nlinarith only [mul_nonneg hW (massDensity_remainder he (C t) (C s)).1]

/-- This time-interval estimate passes from the regularized balance to damping of
unsigned mass. On the toroidal pivot an atom of capacity h carries the coefficient
minus its outward weight flux divided by h. The error from the drift curvature vanishes. -/
theorem toroidal_interval_mass_estimate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {τ : Measure ℝ} {W A₀ A₁ : X → ℝ} {A b : ℝ × X → ℝ}
    {δ K forcing : ℝ} {ε err : ℕ → ℝ} (he : ∀ n, 0 < ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (herr : Tendsto err atTop (𝓝 0)) (hW : AEStronglyMeasurable W μ)
    (h₀ : AEStronglyMeasurable A₀ μ) (h₁ : AEStronglyMeasurable A₁ μ)
    (hi₀ : Integrable (fun x => |W x| * |A₀ x|) μ) (hi₁ : Integrable (fun x => |W x| * |A₁ x|) μ)
    (hA : Integrable A (τ.prod μ)) (hb : AEStronglyMeasurable b (τ.prod μ))
    (hib : Integrable (fun p => |b p| * |A p|) (τ.prod μ))
    (hiW : Integrable (fun p : ℝ × X => W p.2* |A p|) (τ.prod μ))
    (hdamp : ∀ᵐ p ∂τ.prod μ, b p ≤ -δ*W p.2)
    (balance : ∀ n, (∫ x, W x*massDensity (ε n) (A₁ x) ∂μ) -
      (∫ x, W x*massDensity (ε n) (A₀ x) ∂μ) ≤
      (∫ p, b p*massDensity (ε n) (A p) ∂τ.prod μ) +
      K*(∫ p, (A p)^2*massCurvature (ε n) (A p) ∂τ.prod μ) + forcing + err n) :
    (∫ x, W x* |A₁ x| ∂μ) - (∫ x, W x* |A₀ x| ∂μ) +
      δ*(∫ p : ℝ × X, W p.2* |A p| ∂τ.prod μ) ≤ forcing := by
  have l₀ := weighted_unsigned_mass_limit he he0 h₀ hW hi₀
  have l₁ := weighted_unsigned_mass_limit he he0 h₁ hW hi₁
  have lb := weighted_unsigned_mass_limit he he0 hA.aestronglyMeasurable hb hib
  have ld := toroidal_curvature_defect_limit he he0 hA
  have le := le_of_tendsto_of_tendsto' (l₁.sub l₀)
    (((lb.add ((tendsto_const_nhds (x := K)).mul ld)).add (tendsto_const_nhds (x := forcing))).add herr) balance
  have hbI : Integrable (fun p => b p* |A p|) (τ.prod μ) := by
    apply hib.mono' (hb.mul hA.abs.aestronglyMeasurable)
    filter_upwards with p
    simp
  have hbulk : (∫ p, b p* |A p| ∂τ.prod μ) ≤ -δ*(∫ p : ℝ × X, W p.2* |A p| ∂τ.prod μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hbI (hiW.const_mul _)
    filter_upwards [hdamp] with p hp
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  linarith only [le,hbulk]

end Cowling.Weak
