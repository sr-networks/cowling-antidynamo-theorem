module

public import Cowling.WeakToroidalAdmissibility
public import Cowling.WeakWeightProduct

@[expose] public section

/-! The physical Faraday graph contains the weighted nonlinear test, with one
matching test value on each toroidal cavity. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

def weightedToroidalTest {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b : Field) :=
  weightProduct W (nonlinearToroidalTest he b)

def weightedToroidalCurrent {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b j : Field) :=
  weightProduct W (nonlinearToroidalCurrent he b j)+weightCross W (nonlinearToroidalTest he b)

theorem weightedToroidalTest_ae {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b : Field) :
    weightedToroidalTest W he b =ᵐ[volume] fun x => (W.value x*massSlope ε (toroidalAmplitude x (b x))) • unitCavityField x := by
  filter_upwards [weightProduct_ae W (nonlinearToroidalTest he b),nonlinearToroidalTest_ae he b] with x hx h
  change weightProduct W (nonlinearToroidalTest he b) x = _
  rw [hx,h,toroidalTestValue,smul_smul]

theorem weightedToroidalCurrent_ae {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b j : Field) :
    weightedToroidalCurrent W he b j =ᵐ[volume] fun x => W.value x • toroidalTestCurrent ε x (b x) (j x)+
      cross3 (W.grad x) (toroidalTestValue ε x (b x)) := by
  filter_upwards [Lp.coeFn_add (weightProduct W (nonlinearToroidalCurrent he b j)) (weightCross W (nonlinearToroidalTest he b)),
    weightProduct_ae W (nonlinearToroidalCurrent he b j),weightCross_ae W (nonlinearToroidalTest he b),
    nonlinearToroidalTest_ae he b,nonlinearToroidalCurrent_ae he b j] with x h hW hD hT hK
  change (weightProduct W (nonlinearToroidalCurrent he b j)+weightCross W (nonlinearToroidalTest he b)) x = _
  rw [h,Pi.add_apply,hW,hD,hT,hK]

/-- The global weak product rule supplies both contributions to the test current.
The distributional identity holds across every interface and the current vanishes in the vacuum. -/
theorem weighted_nonlinear_toroidal_graph {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε)
    {b j : Field} (hg : CurlGraph G b j) (ha : Axisymmetric b) :
    CurlGraph G (weightedToroidalTest W he b) (weightedToroidalCurrent W he b j) := by
  obtain ⟨F,K,hF,hK,hs⟩ := approximate_nonlinear_toroidal_test he hg ha
  have hgraph (n) : CurlGraph univ (weightProduct W (F n)) (weightProduct W (K n)+weightCross W (F n)) := by
    obtain ⟨f,hsm,hf,hk,hd,hθ⟩ := hs n
    exact weighted_smooth_toroidal_graph W hsm hf hk hd hθ
  have h := (isClosed_curlGraph univ).mem_of_tendsto
    ((((weightProduct_continuous W).tendsto _).comp hF).prodMk_nhds
      ((((weightProduct_continuous W).tendsto _).comp hK).add (((weightCross_continuous W).tendsto _).comp hF)))
    (Eventually.of_forall hgraph)
  refine ⟨h.solenoidal,h.curl_eq,?_⟩
  filter_upwards [ae_restrict_of_ae (s := Gᶜ) (weightedToroidalCurrent_ae W he b j),hg.vacuum,W.vacuum] with x hx hj hW
  simp [hx,hj,hW,toroidalTestCurrent,cross3,azimuthalPart,toroidalAmplitude]

/-- At almost every axisymmetric solution time the nonlinear test is admissible. Its
trace on every bounded off-axis cavity uses that cavity's own normalized circulation. -/
theorem solution_weighted_toroidal_test {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B t) →
      CurlGraph G (weightedToroidalTest W he (B t)) (weightedToroidalCurrent W he (B t) (J t)) ∧
      ∀ D ∈ vacuumComponents G, Bornology.IsBounded D → (∀ x ∈ D, rhoSquared3 x ≠ 0) →
        ∀ R : ℝ, (∀ᵐ x ∂volume.restrict D, W.value x = R) →
          CarriesMode D (weightedToroidalTest W he (B t)) (R*massSlope ε (normalizedCavityMoment D (B t))) := by
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with t hg ht
  intro ha
  refine ⟨weighted_nonlinear_toroidal_graph W he hg ha,?_⟩
  intro D hD hbd hgap R hR
  have hA := (solution_cavity_mode_storage geo hD hbd hgap sol ht ha (ε := ε) hR).1
  exact physical_mass_test_cavity (vacuumComponent_open_disjoint hD).1.measurableSet hgap hA hR (weightedToroidalTest_ae W he _)

/-- At admissible endpoint times the entire mass increment is bounded by the two
physical Faraday fluxes. No separate hypothesis about the nonlinear test current is required. -/
theorem solution_weighted_mass_flux {G : Set (E 3)} (W : ToroidalTestWeight G)
    (hW : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) {ε : ℝ} (he : 0 < ε)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hgs : CurlGraph G (B s) (J s)) (hgt : CurlGraph G (B t) (J t))
    (has : Axisymmetric (B s)) (hat : Axisymmetric (B t)) :
    let m := fun r => weightedMass angularMeasure ε W.value (physicalCirculation (B r))
    (∫ r in Ioc s t, emfPair G c B J (weightedToroidalCurrent W he (B s) (J s)) r) ≤ m t-m s ∧
      m t-m s ≤ ∫ r in Ioc s t, emfPair G c B J (weightedToroidalCurrent W he (B t) (J t)) r := by
  have hb := hW.mono (fun x hx => And.intro hx ((le_abs_self _).trans (W.value_bound x)))
  obtain ⟨T,hT,h⟩ := solution_physical_mass_flux_bounds sol he W.value_measurable.aestronglyMeasurable hb
  have hEq (b) : T b = weightedToroidalTest W he b := Lp.ext ((hT b).trans (weightedToroidalTest_ae W he b).symm)
  apply h s t hs hst <;> rw [hEq]
  · exact weighted_nonlinear_toroidal_graph W he hgs has
  · exact weighted_nonlinear_toroidal_graph W he hgt hat

end Cowling.Weak
