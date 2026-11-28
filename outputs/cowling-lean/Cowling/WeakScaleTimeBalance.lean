module

public import Cowling.WeakScaleDissipation
public import Cowling.WeakUniformMagneticEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- These are the diffusion loss and the transport error in the regularized
Faraday balance, divided by the circulation scale used for that test. -/
def scaleJoule (G : Set (E 3)) (k : ℕ) (b j : Field) : ℝ :=
  (circulationScale k)⁻¹*toroidalJoule (unitCirculationWeight G) (circulationScale_pos k) b j

def scaleTransport (G : Set (E 3)) (k : ℕ) (b : Field) : ℝ :=
  (circulationScale k)⁻¹*toroidalDriftDefect (unitCirculationWeight G) (circulationScale k) b

/-- At any endpoint the total regularized mass includes every cavity. Its
quadratic bound applies even if the endpoint field lacks a global square-integrable curl. -/
theorem unit_mass_quadratic_bound {G : Set (E 3)} {h : ℝ} (hh : 0 < h) (b : Field) :
    let N := weightedMass angularMeasure h (unitCirculationWeight G).value (physicalCirculation b)
    0 ≤ N ∧ N ≤ ‖physicalCirculation b‖^2/(2*h) := by
  let u := physicalCirculation b
  have hm := weightedMass_integrable (M := (1:ℝ)) hh (μ := angularMeasure) (W := fun _ => 1)
    aestronglyMeasurable_const (ae_of_all _ (fun _ => ⟨zero_le_one,le_rfl⟩)) u
  have hi := (memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  simp only [weightedMass,unitCirculationWeight,one_mul] at *
  refine ⟨integral_nonneg (fun _ => (massDensity_bounds hh _).1),?_⟩
  have hle := integral_mono hm (hi.div_const (2*h)) (fun x => (massDensity_bounds hh (u x)).2.2)
  simpa only [integral_div,←real_L2_norm_sq] using hle

/-- The integrated nonlinear Faraday balance controls the scaled diffusion
for each test. Initial storage and the integrated rotational forcing have
bounds independent of the endpoint time. -/
theorem single_scale_time_balance {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ k₀ C : ℝ, 0 ≤ k₀ ∧ 0 ≤ C ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ‖B 0‖ ≤ 1 → ∀ T > (0:ℝ), ∀ k : ℕ,
        IntegrableOn (fun r => scaleJoule G k (B r) (J r)) (Ioc 0 T) ∧
        IntegrableOn (fun r => scaleTransport G k (B r)) (Ioc 0 T) ∧
        a/2*(∫ r in Ioc 0 T, scaleJoule G k (B r) (J r)) ≤
          (circulationScale k)⁻¹*(C+‖physicalCirculation‖^2/(2*circulationScale k))+
            k₀*(∫ r in Ioc 0 T, scaleTransport G k (B r)) := by
  let W := unitCirculationWeight G
  have hW : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x := ae_of_all _ (fun _ => zero_le_one)
  obtain ⟨R,hR,hrot⟩ := unit_weight_remainder_bound geo
  obtain ⟨P,hP,hforcing⟩ := solution_integrated_meridional_field geo ha hM hL
  obtain ⟨k₀,hk₀,hpow⟩ := solution_spatial_toroidal_remainder geo W hW ha hL (η₁ := M)
  let C := R*L*P
  have hRL := mul_nonneg hR hL
  refine ⟨k₀,C,hk₀,mul_nonneg hRL hP.le,?_⟩
  intro c hc B J sol hs hB T hT k
  let h := circulationScale k
  have hh : 0 < h := circulationScale_pos k
  let D := fun r => toroidalJoule W hh (B r) (J r)
  let Z := fun r => toroidalDriftDefect W h (B r)
  let f := fun r => ‖meridionalProjection (B r)‖
  let N := fun r => weightedMass angularMeasure h W.value (physicalCirculation (B r))
  let power := fun r => emfPair G c B J (weightedToroidalCurrent W hh (B r) (J r)) r
  have hd : IntegrableOn D (Ioc 0 T) := toroidalJoule_integrable W hh sol le_rfl
  have hz : Tendsto circulationScale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzi : IntegrableOn Z (Ioc 0 T) := ((solution_conductor_drift_defect geo W
    (ae_of_all _ (fun _ => zero_le_one)) ha hM hL hc sol hs hT circulationScale_pos hz).1 k).mono_set Ioc_subset_Icc_self
  have hfi : IntegrableOn f (Ioc 0 T) := ((meridionalProjection.continuous.comp_continuousOn
    (sol.continuous.mono (fun _ z => z.1))).norm.integrableOn_compact (K := Icc 0 T) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsym : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r) := (ae_restrict_mem (measurableSet_Ici (a := (0:ℝ)))).mono (fun r hr => solution_preserves_initial_symmetry geo ha hM hL hc sol hs hr)
  obtain ⟨hpi,hnb⟩ := solution_toroidal_mass_identity geo W hh hW ha hM hL hc sol hsym (s := 0) le_rfl hT.le
  have hμ := Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ z => z.1.le) (le_refl volume)
  have he : ∀ᵐ r ∂volume.restrict (Ioc 0 T), power r+a/2*D r ≤ R*L*f r+k₀*Z r := by
    filter_upwards [ae_mono hμ (hpow c hc B J sol h hh),ae_mono hμ (hrot ha hM hL hc sol hs)] with r hp hr
    exact hp.2.trans (add_le_add (hr _ hh) le_rfl)
  have hi := integral_mono_ae (hpi.add (hd.const_mul (a/2))) ((hfi.const_mul (R*L)).add (hzi.const_mul k₀)) he
  simp only [Pi.add_apply] at hi
  rw [integral_add hpi (hd.const_mul _),integral_add (hfi.const_mul _) (hzi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,←hnb] at hi
  have hfo := (hforcing hc sol hs le_rfl hT.le).trans (mul_le_of_le_one_right hP.le hB)
  have hNt := (unit_mass_quadratic_bound (G := G) hh (B T)).1
  have hN₀ := (unit_mass_quadratic_bound (G := G) hh (B 0)).2
  have hn := (physicalCirculation.le_opNorm (B 0)).trans (mul_le_of_le_one_right (norm_nonneg _) hB)
  have hn' := div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn) (by positivity : 0 ≤ 2*h)
  have hbal : a/2*(∫ r in Ioc 0 T, D r) ≤ C+‖physicalCirculation‖^2/(2*h)+k₀*(∫ r in Ioc 0 T, Z r) := by
    change N T-N 0+a/2*(∫ r in Ioc 0 T, D r) ≤ R*L*(∫ r in Ioc 0 T, f r)+k₀*(∫ r in Ioc 0 T, Z r) at hi
    linarith only [hi,hNt,hN₀.trans hn',mul_le_mul_of_nonneg_left hfo hRL]
  refine ⟨hd.const_mul _,hzi.const_mul _,?_⟩
  simp only [scaleJoule,scaleTransport,integral_const_mul]
  change a/2*(h⁻¹*(∫ r in Ioc 0 T, D r)) ≤ h⁻¹*(C+‖physicalCirculation‖^2/(2*h))+k₀*(h⁻¹*(∫ r in Ioc 0 T, Z r))
  nlinarith only [mul_le_mul_of_nonneg_left hbal (inv_nonneg.mpr hh.le)]

/-- Summing the time balances gives a bound growing linearly with time whose
linear coefficient is independent of the number of nonlinear test fields. -/
theorem summed_scale_time_balance {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ‖B 0‖ ≤ 1 → ∀ T > (0:ℝ),
        (∫ r in Ioc 0 T, ∑ k ∈ Finset.range n, scaleJoule G k (B r) (J r)) ≤ A+H*T := by
  obtain ⟨k₀,C,hk,hC,hbal⟩ := single_scale_time_balance geo ha hM hL
  let d := a/(4*(k₀+1))
  have hd : 0 < d := div_pos ha (by positivity)
  have hdK : k₀*d ≤ a/4 := by
    have he : d*(4*(k₀+1)) = a := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hd]
  let V := volume.real G*(2/d)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨4/a*(k₀*V),by positivity,?_⟩
  intro n
  let S := Finset.range n
  let cost := fun k => (circulationScale k)⁻¹*(C+‖physicalCirculation‖^2/(2*circulationScale k))
  have hcost k : 0 ≤ cost k := by dsimp [cost]; have := circulationScale_pos k; positivity
  refine ⟨4/a*(∑ k ∈ S, cost k),mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => hcost k)),?_⟩
  intro c hc B J sol hs hb T hT
  let D := fun k r => scaleJoule G k (B r) (J r)
  let Z := fun k r => scaleTransport G k (B r)
  let I := Ioc (0:ℝ) T
  have h k := hbal hc sol hs hb T hT k
  have hiD : IntegrableOn (fun r => ∑ k ∈ S, D k r) I := integrable_finsetSum _ (fun k _ => (h k).1)
  have hiZ : IntegrableOn (fun r => ∑ k ∈ S, Z k r) I := integrable_finsetSum _ (fun k _ => (h k).2.1)
  have hiV : IntegrableOn (fun _ : ℝ => V) I := by dsimp [I]; exact integrable_const _
  let total := ∫ r in I, ∑ k ∈ S, D k r
  have hdint : a/2*total ≤ (∑ k ∈ S, cost k)+k₀*(∫ r in I, ∑ k ∈ S, Z k r) := by
    dsimp only [total]
    rw [integral_finsetSum _ (fun k _ => (h k).1),integral_finsetSum _ (fun k _ => (h k).2.1),
      Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => (h k).2.2)
  have hs' : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r) := (ae_restrict_mem (measurableSet_Ici (a := (0:ℝ)))).mono (fun r hr =>
    solution_preserves_initial_symmetry geo ha hM hL hc sol hs hr)
  have hμ := Measure.restrict_mono (show I ⊆ Ici 0 from fun _ z => z.1.le) (le_refl volume)
  have hp : ∀ᵐ r ∂volume.restrict I, (∑ k ∈ S, Z k r) ≤ d*(∑ k ∈ S, D k r)+V := by
    filter_upwards [ae_mono hμ sol.graph,ae_mono hμ hs'] with r hg hsym
    exact summed_drift_integral geo hd hg hsym n
  have hsp := integral_mono_ae hiZ ((hiD.const_mul d).add hiV) hp
  simp only [Pi.add_apply] at hsp
  rw [integral_add (hiD.const_mul d) hiV,integral_const_mul,setIntegral_const,smul_eq_mul] at hsp
  have hlen : volume.real I = T := by simp [I,Real.volume_real_Ioc_of_le hT.le]
  rw [hlen] at hsp
  have hpos : 0 ≤ total := integral_nonneg (fun r => Finset.sum_nonneg (fun k _ =>
    mul_nonneg (inv_nonneg.mpr (circulationScale_pos k).le) (toroidalJoule_nonneg _ (circulationScale_pos k)
      (ae_of_all _ (fun _ => zero_le_one)) (B r) (J r))))
  have hmain : a/4*total ≤ (∑ k ∈ S, cost k)+k₀*V*T := by
    nlinarith only [hdint,mul_le_mul_of_nonneg_left hsp hk,mul_le_mul_of_nonneg_right hdK hpos]
  have heq : (4/a)*(a/4) = 1 := by field_simp
  change total ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 4/a),
    congrArg (fun z : ℝ => z*total) heq]

end Cowling.Weak
