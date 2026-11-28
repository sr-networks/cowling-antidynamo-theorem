module

public import Cowling.WeakUnsignedCirculation
public import Cowling.WeakComponentEnergy
public import Cowling.WeakToroidalScales

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The scaled Joule loss controls the global current of the regularized
circulation test, including the transmission condition at every cavity. -/
theorem test_current_le_scaled_joule {G : Set (E 3)} {h : ℝ} (hh : 0 < h) (b j : Field) :
    ‖nonlinearToroidalCurrent hh b j‖^2 ≤ h⁻¹*toroidalJoule (unitCirculationWeight G) hh b j := by
  let K := nonlinearToroidalCurrent hh b j
  let W := unitCirculationWeight G
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp K).aestronglyMeasurable).mp (Lp.memLp K)
  rw [←field_energy_integral,toroidalJoule,L2.inner_def,←integral_const_mul]
  apply integral_mono_ae hi ((L2.integrable_inner (𝕜 := ℝ) j (weightProduct W K)).const_mul _)
  filter_upwards [nonlinearToroidalCurrent_ae hh b j,toroidalJoule_density W hh b j] with x hK hJ
  rw [hK,hJ]
  let A := toroidalAmplitude x (b x)
  have hpos : 0 ≤ massCurvature h A := by unfold massCurvature; positivity
  have hc := (le_abs_self _).trans ((mass_multipliers hh).2.2 A)
  change ‖massCurvature h A • (j x-azimuthalPart x (j x))‖^2 ≤ h⁻¹*(1*massCurvature h A*_)
  rw [norm_smul,Real.norm_of_nonneg hpos,mul_pow,one_mul]
  nlinarith only [mul_nonneg (mul_nonneg hpos (sub_nonneg.mpr hc)) (sq_nonneg ‖j x-azimuthalPart x (j x)‖)]

/-- The global Maxwell estimate and the angular current estimate control both
the magnetic test and its coefficient at the axis by the same scaled Joule loss. -/
theorem regularized_test_coercivity {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b → ∀ {h : ℝ} (hh : 0 < h),
      let F := nonlinearToroidalTest hh b
      let D := h⁻¹*toroidalJoule (unitCirculationWeight G) hh b j
      ‖F‖^2 ≤ C*D ∧ ∃ q : ScalarField,
        (q =ᵐ[volume] fun x => massSlope h (toroidalAmplitude x (b x))*(rhoSquared3 x)⁻¹) ∧ ‖q‖^2 ≤ D := by
  obtain ⟨C,hC,hmax⟩ := geometry_component_maxwell geo
  let H := C*(1+‖meridionalProjection‖)
  have hH : 0 < H := mul_pos (zero_lt_one.trans_le hC) (by positivity)
  refine ⟨H^2,sq_pos_of_pos hH,?_⟩
  intro b j hg hs h hh
  let F := nonlinearToroidalTest hh b
  let K := nonlinearToroidalCurrent hh b j
  have hF := nonlinearToroidalTest_ae hh b
  have ht := nonlinear_toroidal_graph hh hg hs
  obtain ⟨haxis,hfix⟩ := circulation_mode_symmetry (v := F) (p := massSlope h) hs hF
  have hm := (hmax ht haxis).2
  rw [hfix] at hm
  have hK := test_current_le_scaled_joule (G := G) hh b j
  obtain ⟨q,hq,hqN⟩ := toroidal_angular_current_bound ht haxis
  constructor
  · have h1 : ‖F‖ ≤ H*‖K‖ := hm.trans (calc
      _ ≤ C*(‖meridionalProjection‖*‖K‖) := mul_le_mul_of_nonneg_left (meridionalProjection.le_opNorm _) (zero_le_one.trans hC)
      _ ≤ H*‖K‖ := by dsimp [H]; nlinarith only [mul_nonneg (zero_le_one.trans hC) (norm_nonneg K)])
    exact ((sq_le_sq₀ (norm_nonneg F) (mul_nonneg hH.le (norm_nonneg K))).mpr h1).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hK (sq_nonneg _))
  · refine ⟨q,?_,((sq_le_sq₀ (norm_nonneg q) (norm_nonneg K)).mpr (hqN.trans (physicalComponent_norm 2 K))).trans hK⟩
    filter_upwards [hq,hF] with x hx hy
    rw [hx,hy,toroidalTestValue,angularCoefficient_mode]

/-- Near the axis, the angular coefficient of each test controls its drift.
Away from the axis the scaled errors telescope. The estimate holds pointwise
before integration and has a remainder independent of the number of tests. -/
theorem summed_drift_pointwise {d : ℝ} (hd : 0 < d) (n : ℕ) (x b : E 3) :
    (∑ k ∈ Finset.range n, (circulationScale k)⁻¹*massCurvature (circulationScale k) (toroidalAmplitude x b)*‖azimuthalPart x b‖^2) ≤
      d*(∑ k ∈ Finset.range n, (massSlope (circulationScale k) (toroidalAmplitude x b)*(rhoSquared3 x)⁻¹)^2)+2/d := by
  let A := toroidalAmplitude x b
  let u := rhoSquared3 x
  have hu : 0 ≤ u := by dsimp [u,rhoSquared3]; positivity
  have heq (k) : (circulationScale k)⁻¹*massCurvature (circulationScale k) A*‖azimuthalPart x b‖^2 =
      scaledDrift (circulationScale k) A*u⁻¹ := by rw [azimuthalPart_norm_sq]; dsimp [scaledDrift,A,u]; ring
  change (∑ k ∈ Finset.range n, (circulationScale k)⁻¹*massCurvature (circulationScale k) A*_) ≤ _
  simp_rw [heq]
  by_cases h : u ≤ d
  · have hterm k : scaledDrift (circulationScale k) A*u⁻¹ ≤ d*(massSlope (circulationScale k) A*u⁻¹)^2 := by
      have ht := mul_le_mul_of_nonneg_right (scaledDrift_le_slope_sq (circulationScale_pos k) A).2 (inv_nonneg.mpr hu)
      by_cases hz : u = 0
      · simp [hz]
      · have he : (massSlope (circulationScale k) A)^2*u⁻¹ = u*(massSlope (circulationScale k) A*u⁻¹)^2 := by field_simp
        rw [he] at ht
        exact ht.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    have hsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hterm k)
    rw [←Finset.mul_sum] at hsum
    exact hsum.trans (le_add_of_nonneg_right (by positivity))
  · have hp : d < u := lt_of_not_ge h
    have ht := mul_le_mul_of_nonneg_right (scaledDrift_sum n A) (inv_nonneg.mpr hu)
    rw [←Finset.sum_mul]
    have htwo : 2*u⁻¹ ≤ 2/d := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hd hp.le) (by norm_num)
    exact (ht.trans htwo).trans (le_add_of_nonneg_left (mul_nonneg hd.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

/-- The transport errors of all the tests can be absorbed near the axis with
any prescribed coefficient. Their combined remainder away from the axis depends
on the conductor volume and the chosen cutoff, independently of the number of scales. -/
theorem summed_drift_integral {G : Set (E 3)} (geo : Geometry G) {d : ℝ} (hd : 0 < d)
    {b j : Field} (hg : CurlGraph G b j) (hs : Axisymmetric b) (n : ℕ) :
    (∑ k ∈ Finset.range n, (circulationScale k)⁻¹*toroidalDriftDefect (unitCirculationWeight G) (circulationScale k) b) ≤
      d*(∑ k ∈ Finset.range n, (circulationScale k)⁻¹*toroidalJoule (unitCirculationWeight G) (circulationScale_pos k) b j)+
        volume.real G*(2/d) := by
  let W := unitCirculationWeight G
  let z := fun k x => W.value x*massCurvature (circulationScale k) (toroidalAmplitude x (b x))*‖azimuthalPart x (b x)‖^2
  let D := fun k => (circulationScale k)⁻¹*toroidalJoule W (circulationScale_pos k) b j
  obtain ⟨_,_,htest⟩ := regularized_test_coercivity geo
  choose q hq hN using fun k => (htest hg hs (circulationScale_pos k)).2
  have hzi k : IntegrableOn (z k) G := toroidal_drift_integrable W (circulationScale_pos k) b
  have hqi k : Integrable (fun x => q k x^2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp (q k)).aestronglyMeasurable).mp (Lp.memLp _)
  have hqI k : (∫ x in G, q k x^2) ≤ D k := by
    have h := integral_mono_measure (μ := volume.restrict G) (ν := volume) Measure.restrict_le_self
      (ae_of_all _ (fun x => sq_nonneg (q k x))) (hqi k)
    rw [←real_L2_norm_sq] at h
    exact h.trans (hN k)
  let Z := fun x => ∑ k ∈ Finset.range n, (circulationScale k)⁻¹*z k x
  let Q := fun x => ∑ k ∈ Finset.range n, (q k x)^2
  have hZ : IntegrableOn Z G := integrable_finsetSum _ (fun k _ => (hzi k).const_mul _)
  have hQ : IntegrableOn Q G := integrable_finsetSum _ (fun k _ => (hqi k).integrableOn)
  have hconst : IntegrableOn (fun _ : E 3 => 2/d) G := integrableOn_const geo.bounded.measure_lt_top.ne
  have hp : ∀ᵐ x ∂volume.restrict G, Z x ≤ d*Q x+2/d := by
    filter_upwards [ae_restrict_of_ae (s := G) (ae_all_iff.mpr hq)] with x hx
    simpa only [Z,z,W,unitCirculationWeight,one_mul,Q,hx,mul_assoc] using summed_drift_pointwise hd n x (b x)
  have h := integral_mono_ae hZ ((hQ.const_mul d).add hconst) hp
  change (∫ x in G, ∑ k ∈ Finset.range n, (circulationScale k)⁻¹*z k x) ≤
    ∫ x in G, d*Q x+2/d at h
  rw [integral_finsetSum _ (fun k _ => (hzi k).const_mul _),integral_add (hQ.const_mul d) hconst,
    integral_const_mul,setIntegral_const,smul_eq_mul] at h
  simp_rw [integral_const_mul] at h
  have hQn : (∫ x in G, Q x) ≤ ∑ k ∈ Finset.range n, D k := by
    rw [show (∫ x in G, Q x) = ∑ k ∈ Finset.range n, ∫ x in G, q k x^2 from
      integral_finsetSum _ (fun k _ => (hqi k).integrableOn)]
    exact Finset.sum_le_sum (fun k _ => hqI k)
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hQn hd.le) _)

end Cowling.Weak
