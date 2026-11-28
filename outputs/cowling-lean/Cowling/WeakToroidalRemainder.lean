module

public import Cowling.WeakToroidalDrift

@[expose] public section

/-! The weak toroidal mass estimate leaves two explicit spatial terms: forcing
from the meridional field and the induction power paired with the gradient of the weight. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

def toroidalRemainderDensity {G : Set (E 3)} (W : ToroidalTestWeight G) (ε : ℝ)
    (c : Coefficients) (r : ℝ) (x b j : E 3) :=
  W.value x*massCurvature ε (toroidalAmplitude x b)*inner ℝ (cross3 (c.velocity r x) (b-azimuthalPart x b)) (j-azimuthalPart x j) +
    inner ℝ (cross3 (c.velocity r x) b-c.eta (r,x) • j) (cross3 (W.grad x) (toroidalTestValue ε x b))

def toroidalDriftDefect {G : Set (E 3)} (W : ToroidalTestWeight G) (ε : ℝ) (b : Field) :=
  ∫ x in G, W.value x*massCurvature ε (toroidalAmplitude x (b x))*‖azimuthalPart x (b x)‖^2

/-- The regularized transport error is spatially integrable for every
finite-energy field, at each positive regularization scale. -/
theorem toroidal_drift_integrable {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b : Field) :
    IntegrableOn (fun x => W.value x*massCurvature ε (toroidalAmplitude x (b x))*‖azimuthalPart x (b x)‖^2) G := by
  let C := circulationProduct (massCurvature ε) (mass_multipliers he).2.1 (mass_multipliers he).2.2 b (azimuthalProjection b)
  apply (L2.integrable_inner (𝕜 := ℝ) (azimuthalProjection b) (weightProduct W C)).integrableOn.congr
  filter_upwards [ae_restrict_of_ae (s := G) (weightProduct_ae W C),
    ae_restrict_of_ae (s := G) (boundedFieldProduct_ae _ ((mass_multipliers he).2.1.measurable.comp (toroidalAmplitude_measurable b))
      (fun x => (mass_multipliers he).2.2 (toroidalAmplitude x (b x))) (azimuthalProjection b)),ae_restrict_of_ae (s := G) (azimuthalProjection_ae b)] with x hx hy hb
  change C x = _ at hy
  rw [hx,hy,hb,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [Function.comp_apply]; ring

/-- Both remaining physical terms are spatially integrable for almost every time.
Their sum gives the induction power bound after the toroidal drift is absorbed. -/
theorem solution_spatial_toroidal_remainder {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L → ∀ (B J : ℝ → Field), Solution G c B J →
      ∀ (ε : ℝ) (he : 0 < ε), ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)),
      let f := fun x => toroidalRemainderDensity W ε c r x (B r x) (J r x)
      IntegrableOn f G ∧ emfPair G c B J (weightedToroidalCurrent W he (B r) (J r)) r+
        (η₀/2)*toroidalJoule W he (B r) (J r) ≤ (∫ x in G, f x)+k*toroidalDriftDefect W ε (B r) := by
  obtain ⟨V,_,hV⟩ := uniform_velocity_bound (η₀ := η₀) (η₁ := η₁) geo.isOpen.measurableSet geo.bounded hL
  let k := V^2/(2*η₀)
  refine ⟨k,div_nonneg (sq_nonneg _) (by positivity),?_⟩
  intro c hc B J sol ε he
  filter_upwards [conductorEmf_ae geo hη hL hc B J,conductorEmf_ae geo hη hL hc (meridionalProjection ∘ B) (fun _ => 0),
    hc.2.2.2.2.2.2,hV c hc,sol.graph] with r hE hM hηr hv hg
  let b := B r
  let j := J r
  let E := conductorEmf G c B J r
  let H := conductorEmf G c (meridionalProjection ∘ B) (fun _ => 0) r
  let K := weightProduct W (nonlinearToroidalCurrent he b j)
  let Q := weightCross W (nonlinearToroidalTest he b)
  let f := fun x => toroidalRemainderDensity W ε c r x (b x) (j x)
  let P := fun x => inner ℝ (cross3 (c.velocity r x) (b x)-c.eta (r,x) • j x) ((weightedToroidalCurrent W he b j) x)
  let D := fun x => W.value x*massCurvature ε (toroidalAmplitude x (b x))*‖j x-azimuthalPart x (j x)‖^2
  let Z := fun x => W.value x*massCurvature ε (toroidalAmplitude x (b x))*‖azimuthalPart x (b x)‖^2
  have heq : E =ᵐ[volume.restrict G] fun x => cross3 (c.velocity r x) (b x)-c.eta (r,x) • j x := by
    filter_upwards [ae_restrict_of_ae (s := G) hE,ae_restrict_mem geo.isOpen.measurableSet] with x hx h
    simpa only [conductorEmfFun,indicator_of_mem h] using hx
  have hme : H =ᵐ[volume.restrict G] fun x => cross3 (c.velocity r x) (b x-azimuthalPart x (b x)) := by
    filter_upwards [ae_restrict_of_ae (s := G) hM,ae_restrict_mem geo.isOpen.measurableSet,
      ae_restrict_of_ae (s := G) (meridionalProjection_ae b),ae_restrict_of_ae (s := G) (Lp.coeFn_zero (E := Cowling.E 3) (p := 2) (μ := volume))] with x hx h hb hz
    simpa only [conductorEmfFun,indicator_of_mem h,comp_apply,hb,hz,Pi.zero_apply,smul_zero,sub_zero,b] using hx
  have hf : IntegrableOn f G := by
    apply ((L2.integrable_inner (𝕜 := ℝ) H K).integrableOn.add (L2.integrable_inner (𝕜 := ℝ) E Q).integrableOn).congr
    filter_upwards [hme,heq,ae_restrict_of_ae (s := G) (weightProduct_ae W (nonlinearToroidalCurrent he b j)),
      ae_restrict_of_ae (s := G) (nonlinearToroidalCurrent_ae he b j),ae_restrict_of_ae (s := G) (weightCross_ae W (nonlinearToroidalTest he b)),
      ae_restrict_of_ae (s := G) (nonlinearToroidalTest_ae he b)] with x hm h hx h₁ hy h₂
    change inner ℝ (H x) (K x)+inner ℝ (E x) (Q x) = _
    change K x = _ at hx; change Q x = _ at hy
    rw [hm,h,hx,h₁,hy,h₂,toroidalTestCurrent,real_inner_smul_right,real_inner_smul_right]
    dsimp [f,toroidalRemainderDensity]; ring
  have hP : IntegrableOn P G := (L2.integrable_inner (𝕜 := ℝ) E (weightedToroidalCurrent W he b j)).integrableOn.congr
    (heq.mono (fun x h => congrArg (fun z => inner ℝ z ((weightedToroidalCurrent W he b j) x)) h))
  have hD : IntegrableOn D G := (L2.integrable_inner (𝕜 := ℝ) j K).integrableOn.congr (ae_restrict_of_ae (toroidalJoule_density W he b j))
  have hZ : IntegrableOn Z G := toroidal_drift_integrable W he b
  refine ⟨hf,?_⟩
  change (∫ x in G, P x)+(η₀/2)*toroidalJoule W he b j ≤ (∫ x in G, f x)+k*(∫ x in G, Z x)
  rw [toroidalJoule_conductor geo.isOpen.measurableSet W he hg]
  change (∫ x in G, P x)+(η₀/2)*(∫ x in G, D x) ≤ _
  rw [←integral_const_mul,←integral_const_mul,←integral_add hP (hD.const_mul _),←integral_add hf (hZ.const_mul k)]
  apply integral_mono_ae (hP.add (hD.const_mul _)) (hf.add (hZ.const_mul k))
  filter_upwards [ae_restrict_of_ae (s := G) (weightedToroidalCurrent_ae W he b j),ae_restrict_of_ae (s := G) (angularMeasure_ae_iff.mp hw),
    hηr,hv] with x hx hwx hηx hvx
  dsimp only [Pi.add_apply,Pi.mul_apply,P,D,f,Z,toroidalRemainderDensity,k]; rw [hx]
  have hh := toroidal_power_absorb_transport he hη hηx.1 hwx (W.grad x) (c.velocity r x) x (b x) (j x) hvx
  dsimp only at hh
  rw [azimuthalPart_norm_sq]; linarith only [hh]

/-- This interval estimate absorbs toroidal transport in the original weak equation,
retains every cavity increment, and makes the vanishing error explicit. An integrable
upper bound is needed only for the two displayed physical remainder terms. -/
theorem solution_absorbed_balance_with_cavities {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L → ∀ (B J : ℝ → Field), Solution G c B J →
      Axisymmetric (B 0) → ∀ (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) → ∀ T > (0:ℝ),
      Tendsto (fun n => ∫ r in Icc 0 T, toroidalDriftDefect W (ε n) (B r)) atTop (𝓝 0) ∧
      ∀ n s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ p : ℝ → ℝ, IntegrableOn p (Ioc s t) →
      (∀ᵐ r ∂volume.restrict (Ioc s t), (∫ x in G, toroidalRemainderDensity W (ε n) c r x (B r x) (J r x)) ≤ p r) →
      let bulk := fun r => ∫ x in G, W.value x*massDensity (ε n) (physicalCirculation (B r) x) ∂angularMeasure
      bulk t-bulk s + ∑ D ∈ geo.finiteVacuum.toFinset, (toroidalNodeMass (ε n) R (B t) D-toroidalNodeMass (ε n) R (B s) D) +
        (η₀/2)*(∫ r in Ioc s t, toroidalJoule W (he n) (B r) (J r)) ≤
        (∫ r in Ioc s t, p r)+k*(∫ r in Ioc s t, toroidalDriftDefect W (ε n) (B r)) := by
  obtain ⟨k,hk,hpow⟩ := solution_spatial_toroidal_remainder geo W hw hη hL
  refine ⟨k,hk,?_⟩; intro c hc B J sol h₀ ε he hlim T hT
  have hD := solution_conductor_drift_defect geo W (ae_restrict_of_ae (angularMeasure_ae_iff.mp hw)) hη hη₁ hL hc sol h₀ hT he hlim
  refine ⟨hD.2,?_⟩; intro n s t hs hst ht p hip hp
  have hsub : Ioc s t ⊆ Ici 0 := fun _ h => hs.trans h.1.le
  have ha : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r) := (ae_restrict_mem measurableSet_Ici).mono
    (fun _ hr => solution_preserves_initial_symmetry geo hη hη₁ hL hc sol h₀ hr)
  let P := fun r => emfPair G c B J (weightedToroidalCurrent W (he n) (B r) (J r)) r
  let Z := fun r => toroidalDriftDefect W (ε n) (B r)
  let D := fun r => toroidalJoule W (he n) (B r) (J r)
  have hiP : IntegrableOn P (Ioc s t) := (solution_toroidal_mass_identity geo W (he n) hw hη hη₁ hL hc sol ha hs hst).1
  have hiD : IntegrableOn D (Ioc s t) := toroidalJoule_integrable W (he n) sol hs
  have hiZ : IntegrableOn Z (Ioc s t) := (hD.1 n).mono_set (fun _ h => ⟨hs.trans h.1.le,h.2.trans ht⟩)
  have hsp := ae_mono (Measure.restrict_mono hsub (le_refl volume)) (hpow c hc B J sol (ε n) (he n))
  have hineq : ∀ᵐ r ∂volume.restrict (Ioc s t), P r+η₀/2*D r ≤ p r+k*Z r := by
    filter_upwards [hsp,hp] with r hr h using hr.2.trans (add_le_add h (le_refl _))
  have hi := integral_mono_ae (hiP.add (hiD.const_mul (η₀/2))) (hip.add (hiZ.const_mul k)) hineq
  simp only [Pi.add_apply] at hi
  rw [integral_add hiP (hiD.const_mul (η₀/2)),integral_add hip (hiZ.const_mul k),integral_const_mul,integral_const_mul] at hi
  dsimp only
  rw [solution_mass_balance_with_cavities geo W (he n) hw R hR hη hη₁ hL hc sol h₀ hs hst]
  exact hi

end Cowling.Weak
