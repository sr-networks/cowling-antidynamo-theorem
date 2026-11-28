module

public import Cowling.WeakToroidalCurrent
public import Cowling.WeakToroidalTime

@[expose] public section

/-! The whole-space toroidal circulation belongs to the physical inverse-radius
pivot. This realizes the unsigned mass and its time derivative on vector fields. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Cowling.Weak

/-- This measure retains the conductor and every vacuum component in the toroidal pivot. -/
def angularMeasure : Measure (E 3) := volume.withDensity (fun x => ENNReal.ofReal (rhoSquared3 x)⁻¹)

theorem rhoSquared3_nonneg (x : E 3) : 0 ≤ rhoSquared3 x := by unfold rhoSquared3; positivity

theorem angularMeasure_absolutelyContinuous : angularMeasure ≪ volume := withDensity_absolutelyContinuous _ _

theorem angularMeasure_lintegral (f : E 3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂angularMeasure) = ∫⁻ x, ENNReal.ofReal (rhoSquared3 x)⁻¹ * f x := by
  have hρ : Measurable (fun x => ENNReal.ofReal (rhoSquared3 x)⁻¹) := by
    unfold rhoSquared3; fun_prop
  exact lintegral_withDensity_eq_lintegral_mul volume hρ hf

theorem angularMeasure_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E 3 → Y) : (∫ x, f x ∂angularMeasure) = ∫ x, (rhoSquared3 x)⁻¹ • f x := by
  unfold angularMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => ENNReal.ofReal (rhoSquared3 x)⁻¹) by
    unfold rhoSquared3; fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (rhoSquared3_nonneg _))]

theorem toroidalAmplitude_measurable (b : Field) : Measurable (fun x => toroidalAmplitude x (b x)) := by
  have hm := (Lp.stronglyMeasurable b).measurable
  have h (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.measurable.comp hm
  exact ((by fun_prop : Measurable fun x : E 3 => x 0).mul (h 1)).sub
    ((by fun_prop : Measurable fun x : E 3 => x 1).mul (h 0))

theorem azimuthalPart_norm_sq (x b : E 3) :
    ‖azimuthalPart x b‖^2 = (rhoSquared3 x)⁻¹*(toroidalAmplitude x b)^2 := by
  rw [azimuthalPart,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,unitCavityField_norm_sq,mul_comm]

theorem toroidalAmplitude_memLp (b : Field) : MemLp (fun x => toroidalAmplitude x (b x)) 2 angularMeasure := by
  apply (memLp_two_iff_integrable_sq (toroidalAmplitude_measurable b).aestronglyMeasurable).mpr
  have hi := (memLp_two_iff_integrable_sq_norm (azimuthalPart_memLp b).aestronglyMeasurable).mp (azimuthalPart_memLp b)
  refine ⟨((toroidalAmplitude_measurable b).pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg (toroidalAmplitude x (b x))))]
  rw [angularMeasure_lintegral (fun x => ENNReal.ofReal ((toroidalAmplitude x (b x))^2))
    (ENNReal.measurable_ofReal.comp ((toroidalAmplitude_measurable b).pow_const 2))]
  have h := (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg ‖azimuthalPart x (b x)‖))).mp hi.hasFiniteIntegral
  simpa only [azimuthalPart_norm_sq,ENNReal.ofReal_mul (inv_nonneg.mpr (rhoSquared3_nonneg _))] using h

def circulationField (b : Field) : Lp ℝ 2 angularMeasure := (toroidalAmplitude_memLp b).toLp _

theorem circulationField_ae (b : Field) :
    circulationField b =ᵐ[angularMeasure] fun x => toroidalAmplitude x (b x) := (toroidalAmplitude_memLp b).coeFn_toLp

/-- The weighted norm is exactly the full physical azimuthal energy, including the vacuum. -/
theorem circulationField_energy (b : Field) : ‖circulationField b‖^2 = ‖azimuthalProjection b‖^2 := by
  rw [real_L2_norm_sq,←field_energy_integral]
  have h := integral_congr_ae ((circulationField_ae b).mono (fun x hx => congrArg (fun r : ℝ => r^2) hx))
  rw [h,angularMeasure_integral]
  apply integral_congr_ae
  filter_upwards [azimuthalProjection_ae b] with x hx
  rw [hx,azimuthalPart_norm_sq]; rfl

def physicalCirculation : Field →L[ℝ] Lp ℝ 2 angularMeasure := by
  let L : Field →ₗ[ℝ] Lp ℝ 2 angularMeasure := {
    toFun := circulationField
    map_add' := by
      intro b d; apply Lp.ext
      filter_upwards [circulationField_ae (b+d),circulationField_ae b,circulationField_ae d,
        Lp.coeFn_add (circulationField b) (circulationField d),
        angularMeasure_absolutelyContinuous.ae_le (Lp.coeFn_add b d)] with x h hb hd hs hi
      rw [h,hs,hi,Pi.add_apply,Pi.add_apply,hb,hd]; simp [toroidalAmplitude]; ring
    map_smul' := by
      intro k b; apply Lp.ext
      filter_upwards [circulationField_ae (k • b),circulationField_ae b,Lp.coeFn_smul k (circulationField b),
        angularMeasure_absolutelyContinuous.ae_le (Lp.coeFn_smul k b)] with x h hb hs hi
      change circulationField (k • b) x = (k • circulationField b) x
      rw [h,hs,hi,Pi.smul_apply,Pi.smul_apply,hb]; simp [toroidalAmplitude]; ring }
  apply L.mkContinuous 1; intro b
  rw [one_mul]; change ‖circulationField b‖ ≤ ‖b‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [circulationField_energy]
  linarith only [physical_component_energy_split b,sq_nonneg ‖meridionalProjection b‖]

/-- The adjoint of physical circulation lifts a scalar profile into its actual
azimuthal vector field. Its vacuum values therefore enter the global Faraday pairing. -/
theorem physicalCirculation_adjoint_pair (w : Lp ℝ 2 angularMeasure) (b : Field) :
    inner ℝ (physicalCirculation.adjoint w) b =
      ∫ x, (rhoSquared3 x)⁻¹*(w x*toroidalAmplitude x (b x)) := by
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  have h := integral_congr_ae ((circulationField_ae b).mono (fun x hx => congrArg (fun y : ℝ => inner ℝ (w x) y) hx))
  change (∫ x, inner ℝ (w x) (circulationField b x) ∂angularMeasure) = _
  rw [h,angularMeasure_integral]; apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply,smul_eq_mul]

/-- The derivative of the regularized physical mass is the adjoint lift of the
weighted sign multiplier evaluated on the actual circulation of the magnetic field. -/
theorem physical_toroidal_mass_derivative {ε M : ℝ} (he : 0 < ε) (hM : 0 ≤ M)
    {W : E 3 → ℝ} (hm : AEStronglyMeasurable W angularMeasure) (hb : ∀ᵐ x ∂angularMeasure, 0 ≤ W x ∧ W x ≤ M)
    (b : Field) :
    ∃ g : Lp ℝ 2 angularMeasure, (g =ᵐ[angularMeasure] fun x => W x*massSlope ε (toroidalAmplitude x (b x))) ∧
      HasFDerivAt (fun v => weightedMass angularMeasure ε W (physicalCirculation v))
        (innerSL ℝ (physicalCirculation.adjoint g)) b := by
  obtain ⟨g,hg,_,hd⟩ := weightedMass_hasFDerivAt he hM hm hb (physicalCirculation b)
  refine ⟨g,?_,?_⟩
  · filter_upwards [hg,circulationField_ae b] with x hx hy
    change physicalCirculation b x = _ at hy
    rw [hx,hy]
  · have h := hd.comp b physicalCirculation.hasFDerivAt
    have hop : (innerSL ℝ g).comp physicalCirculation = innerSL ℝ (physicalCirculation.adjoint g) := by
      ext v
      exact (ContinuousLinearMap.adjoint_inner_left physicalCirculation v g).symm
    rwa [hop] at h

/-- The physical and angular measures have the same null sets because the
rotation axis has zero physical volume and the density is positive elsewhere. -/
theorem angularMeasure_ae_iff {P : E 3 → Prop} : (∀ᵐ x ∂angularMeasure, P x) ↔ ∀ᵐ x ∂volume, P x := by
  refine ⟨?_,fun h => angularMeasure_absolutelyContinuous.ae_le h⟩
  intro h
  have hm : Measurable (fun x => ENNReal.ofReal (rhoSquared3 x)⁻¹) := by unfold rhoSquared3; fun_prop
  filter_upwards [(ae_withDensity_iff hm).mp h,
    radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx hr
  have hp : 0 < Real.sqrt (rhoSquared3 x) := hr
  exact hx (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mp hp))).ne'

/-- The adjoint lift has the pointwise profile needed to read off its individual
cavity traces directly in the physical Faraday graph. -/
theorem physicalCirculation_adjoint_ae (w : Lp ℝ 2 angularMeasure) :
    physicalCirculation.adjoint w =ᵐ[volume] fun x => w x • unitCavityField x := by
  let v := fun x : E 3 => w x • unitCavityField x
  have hu : Measurable unitCavityField := by
    apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
    apply measurable_pi_iff.mpr; intro i
    fin_cases i <;> simp [rhoSquared3] <;> fun_prop
  have hm : Measurable v := (Lp.stronglyMeasurable w).measurable.smul hu
  have hI := (memLp_two_iff_integrable_sq (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
  have hnorm (x) : ‖v x‖^2 = (rhoSquared3 x)⁻¹*(w x)^2 := by
    dsimp only [v]; rw [norm_smul,mul_pow,unitCavityField_norm_sq,Real.norm_eq_abs,sq_abs,mul_comm]
  have hv : MemLp v 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable,?_⟩
    have h := (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg (w x)))).mp hI.hasFiniteIntegral
    rw [angularMeasure_lintegral (fun x => ENNReal.ofReal ((w x)^2))
      (ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable w).measurable.pow_const 2))] at h
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg ‖v x‖))]
    simpa only [hnorm,ENNReal.ofReal_mul (inv_nonneg.mpr (rhoSquared3_nonneg _))] using h
  have he : physicalCirculation.adjoint w = hv.toLp v := by
    apply ext_inner_right ℝ; intro b
    rw [physicalCirculation_adjoint_pair,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
    change _ = inner ℝ (w x • unitCavityField x) (b x)
    rw [real_inner_smul_left,real_inner_comm,inner_unitCavityField]
    ring
  rw [he]; exact hv.coeFn_toLp

/-- Both supporting planes bound the increment of the entire regularized
toroidal mass. Each plane is the global physical test with the weighted
sign multiplier, including its values in the vacuum. -/
theorem physical_mass_endpoint_tests {ε M : ℝ} (he : 0 < ε)
    {W : E 3 → ℝ} (hm : AEStronglyMeasurable W angularMeasure) (hb : ∀ᵐ x ∂angularMeasure, 0 ≤ W x ∧ W x ≤ M) :
    ∃ T : Field → Field, (∀ b, T b =ᵐ[volume] fun x => (W x*massSlope ε (toroidalAmplitude x (b x))) • unitCavityField x) ∧
      ∀ b d, let F := fun v => weightedMass angularMeasure ε W (physicalCirculation v)
        inner ℝ (T b) (d-b) ≤ F d-F b ∧ F d-F b ≤ inner ℝ (T d) (d-b) := by
  let C := physicalCirculation
  let g (b : Field) := (weightedSlope_memLp he hm hb (C b)).toLp _
  let T (b : Field) := C.adjoint (g b)
  have hg (b : Field) : g b =ᵐ[angularMeasure] fun x => W x*massSlope ε (C b x) :=
    (weightedSlope_memLp he hm hb (C b)).coeFn_toLp
  have hl (b d : Field) : inner ℝ (T b) (d-b) ≤
      weightedMass angularMeasure ε W (C d)-weightedMass angularMeasure ε W (C b) := by
    change inner ℝ (C.adjoint (g b)) _ ≤ _
    rw [ContinuousLinearMap.adjoint_inner_left,map_sub,L2.inner_def,weightedMass,weightedMass,←integral_sub
      (weightedMass_integrable he hm hb (C d)) (weightedMass_integrable he hm hb (C b))]
    apply integral_mono_ae (L2.integrable_inner (g b) (C d-C b))
      ((weightedMass_integrable he hm hb (C d)).sub (weightedMass_integrable he hm hb (C b)))
    filter_upwards [hg b,Lp.coeFn_sub (C d) (C b),hb] with x hx hΔ hW
    rw [hx,hΔ,Pi.sub_apply,Real.inner_apply]
    simp only [Pi.sub_apply]
    nlinarith only [mul_nonneg hW.1 (massDensity_remainder he (C b x) (C d x)).1]
  refine ⟨T,fun b => ?_,?_⟩
  · filter_upwards [physicalCirculation_adjoint_ae (g b),angularMeasure_ae_iff.mp (hg b),
      angularMeasure_ae_iff.mp (circulationField_ae b)] with x h hx hA
    change T b x = _ at h
    change C b x = _ at hA
    rw [h,hx,hA]
  · intro b d
    refine ⟨hl b d,?_⟩
    have h := hl d b
    rw [←neg_sub d b,inner_neg_right] at h
    linarith only [h]

/-- With constant weight on a vacuum mode, the physical mass integral over the
cavity is exactly its capacity times the regularized scalar storage. -/
theorem physical_mass_cavity_storage {b : Field} {W : E 3 → ℝ} {ε R A : ℝ} {D : Set (E 3)}
    (hD : MeasurableSet D) (hgap : ∀ x ∈ D, rhoSquared3 x ≠ 0) (hA : HasToroidalComponent D b A)
    (hW : ∀ᵐ x ∂volume.restrict D, W x = R) :
    (∫ x in D, W x * massDensity ε (physicalCirculation b x) ∂angularMeasure) =
      R * massDensity ε A * cavityCapacity D := by
  classical
  rw [←integral_indicator hD,angularMeasure_integral,cavityCapacity,←integral_const_mul,
    ←integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [angularMeasure_ae_iff.mp (circulationField_ae b),
    (ae_restrict_iff' hD).mp hA,(ae_restrict_iff' hD).mp hW] with x hc ha hw
  change physicalCirculation b x = _ at hc
  by_cases hx : x ∈ D
  · have he := ha hx
    rw [inner_unitCavityField,unitCavityField_norm_sq] at he
    field_simp [hgap x hx] at he
    rw [indicator_of_mem hx,indicator_of_mem hx,hw hx,hc,he,unitCavityField_norm_sq,smul_eq_mul]
    ring
  · simp [hx]

/-- The physical nonlinear test carries one constant circulation on any cavity
where the magnetic amplitude and the weight have constant values. -/
theorem physical_mass_test_cavity {b F : Field} {W : E 3 → ℝ} {ε R A : ℝ} {D : Set (E 3)}
    (hD : MeasurableSet D) (hgap : ∀ x ∈ D, rhoSquared3 x ≠ 0) (hA : HasToroidalComponent D b A)
    (hW : ∀ᵐ x ∂volume.restrict D, W x = R)
    (hF : F =ᵐ[volume] fun x => (W x*massSlope ε (toroidalAmplitude x (b x))) • unitCavityField x) :
    CarriesMode D F (R*massSlope ε A) := by
  filter_upwards [ae_restrict_of_ae (s := D) hF,hA,hW,ae_restrict_mem hD] with x hf ha hw hx
  rw [inner_unitCavityField,unitCavityField_norm_sq] at ha
  have h : toroidalAmplitude x (b x) = A := by
    field_simp [hgap x hx] at ha
    exact ha
  rw [hf,hw,h]

/-- If an endpoint multiplier is in the curl graph, an actual weak solution
bounds the mass increment by its physical Faraday flux. This implication isolates
the graph regularity needed to pass to the nonlinear time-interval balance. -/
theorem solution_physical_mass_flux_bounds {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {ε M : ℝ} (he : 0 < ε)
    {W : E 3 → ℝ} (hm : AEStronglyMeasurable W angularMeasure) (hb : ∀ᵐ x ∂angularMeasure, 0 ≤ W x ∧ W x ≤ M) :
    ∃ T : Field → Field, (∀ b, T b =ᵐ[volume] fun x => (W x*massSlope ε (toroidalAmplitude x (b x))) • unitCavityField x) ∧
      ∀ s t, 0 ≤ s → s ≤ t → ∀ k₀ k₁ : Field, CurlGraph G (T (B s)) k₀ → CurlGraph G (T (B t)) k₁ →
       let m := fun r => weightedMass angularMeasure ε W (physicalCirculation (B r))
       (∫ r in Ioc s t, emfPair G c B J k₀ r) ≤ m t-m s ∧ m t-m s ≤ ∫ r in Ioc s t, emfPair G c B J k₁ r := by
  obtain ⟨T,hT,hbound⟩ := physical_mass_endpoint_tests he hm hb
  refine ⟨T,hT,?_⟩
  intro s t hs hst k₀ k₁ h₀ h₁
  have step (v k : Field) (hv : CurlGraph G v k) : inner ℝ v (B t-B s) = ∫ r in Ioc s t, emfPair G c B J k r := by
    rw [inner_sub_right,real_inner_comm (B t) v,real_inner_comm (B s) v]
    exact (sol.faraday _ _ hv _ _ hs hst).2
  simpa only [step _ _ h₀,step _ _ h₁] using hbound (B s) (B t)

/-- The unsigned physical mass is a pairing with the absolute angular coefficient.
Its weight may be any physical L² function, including separate prescribed constants
in finitely many bounded cavities and a bounded weight on the conductor. -/
theorem physical_unsigned_mass_pair {b : Field} {q : ScalarField}
    (hq : q =ᵐ[volume] fun x => angularCoefficient x (b x)) (w : ScalarField) :
    Integrable (fun x => w x*|physicalCirculation b x|) angularMeasure ∧
      (∫ x, w x*|physicalCirculation b x| ∂angularMeasure) =
        inner ℝ w (lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0) q) := by
  let v : ScalarField := lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0) q
  have hv : v =ᵐ[volume] fun x => ‖q x‖ := lipschitzWith_one_norm.coeFn_compLp _ _
  have he : (fun x => (rhoSquared3 x)⁻¹*(w x*|physicalCirculation b x|)) =ᵐ[volume]
      fun x => inner ℝ (w x) (v x) := by
    filter_upwards [hq,hv,angularMeasure_ae_iff.mp (circulationField_ae b)] with x hx hy hA
    change physicalCirculation b x = _ at hA
    rw [Real.inner_apply,hy,hx,Real.norm_eq_abs,hA,angularCoefficient,abs_div,abs_of_nonneg (rhoSquared3_nonneg _)]
    ring
  have hρ : Measurable (fun x => ENNReal.ofReal (rhoSquared3 x)⁻¹) := by unfold rhoSquared3; fun_prop
  have hI := (L2.integrable_inner w v).congr he.symm
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
    simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr (rhoSquared3_nonneg _)),smul_eq_mul] using hI
  · rw [angularMeasure_integral,L2.inner_def]
    exact integral_congr_ae he

/-- The full weighted unsigned mass of an axisymmetric graph field is bounded
by the vertical current without assuming a scalar balance or a damping weight. -/
theorem physical_unsigned_mass_current_bound {G : Set (E 3)} {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) (w : ScalarField) :
    Integrable (fun x => w x*|physicalCirculation b x|) angularMeasure ∧
      |∫ x, w x*|physicalCirculation b x| ∂angularMeasure| ≤ ‖w‖*‖physicalComponent 2 j‖ := by
  obtain ⟨q,hq,hn⟩ := toroidal_angular_current_bound hg ha
  obtain ⟨hI,h⟩ := physical_unsigned_mass_pair hq w
  refine ⟨hI,?_⟩
  rw [h]
  apply (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left _ (norm_nonneg w))
  exact (lipschitzWith_one_norm.norm_compLp_le _ q).trans (by simpa using hn)

/-- The weighted unsigned mass has a time-square-integrable representative on
every interval of symmetry, with its time norm controlled by the physical current. -/
theorem solution_unsigned_mass_spacetime {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) (w : ScalarField) {T : ℝ} (hT : 0 < T) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 T)
    ∃ m : ℝ → ℝ, MemLp m 2 μ ∧
      (∀ᵐ t ∂μ, Axisymmetric (B t) → m t = ∫ x, w x*|physicalCirculation (B t) x| ∂angularMeasure) ∧
      (∫ t, (m t)^2 ∂μ) ≤ ‖w‖^2*(∫ t, ‖physicalComponent 2 (J t)‖^2 ∂μ) := by
  obtain ⟨Q,hQ,hA,hE⟩ := solution_angular_spacetime_estimate sol hT
  let V : ScalarField → ScalarField := lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0)
  have hV := lipschitzWith_one_norm.lipschitzWith_compLp (p := 2) (μ := (volume : Measure (E 3))) (norm_zero : ‖(0:ℝ)‖ = 0)
  have hV₀ : V 0 = 0 := LipschitzWith.compLp_zero _ _
  have hmem := (hV.comp_memLp hV₀ hQ).continuousLinearMap_comp (innerSL ℝ w)
  have hI := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hQI := (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).mp hQ
  refine ⟨fun t => inner ℝ w (V (Q t)),hmem,?_,?_⟩
  · filter_upwards [hA] with t ht ha using (physical_unsigned_mass_pair (ht ha) w).2.symm
  · apply le_trans _ (mul_le_mul_of_nonneg_left hE (sq_nonneg ‖w‖))
    rw [←integral_const_mul]
    apply integral_mono_ae hI (hQI.const_mul _)
    filter_upwards with t
    rw [←sq_abs,←mul_pow]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    change |inner ℝ w (V (Q t))| ≤ ‖w‖*‖Q t‖
    apply (abs_real_inner_le_norm w (V (Q t))).trans (mul_le_mul_of_nonneg_left _ (norm_nonneg w))
    simpa only [NNReal.coe_one,one_mul] using lipschitzWith_one_norm.norm_compLp_le (norm_zero : ‖(0:ℝ)‖ = 0) (Q t)

/-- The physical current supplies the domination for removing the absolute-value
regularization at every axisymmetric time in the curl graph. -/
theorem physical_unsigned_mass_limit {G : Set (E 3)} {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) (w : ScalarField) {ε : ℕ → ℝ}
    (he : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => weightedMass angularMeasure (ε n) w (physicalCirculation b)) atTop
      (𝓝 (∫ x, w x*|physicalCirculation b x| ∂angularMeasure)) := by
  have hi := (physical_unsigned_mass_current_bound hg ha w).1.norm
  apply weighted_unsigned_mass_limit he hlim (Lp.memLp (physicalCirculation b)).aestronglyMeasurable
    (Lp.stronglyMeasurable w).aestronglyMeasurable
  simpa only [Real.norm_eq_abs,abs_mul,abs_abs] using hi

/-- On intervals of symmetry the regularized mass of the original weak solution
converges in time integral to its unsigned physical mass, with all selected
vacuum contributions retained in the weight. -/
theorem solution_unsigned_mass_time_limit {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) (w : ScalarField) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ w x ∧ w x ≤ M)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 T), Axisymmetric (B t))
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Icc 0 T, weightedMass angularMeasure (ε n) w (physicalCirculation (B t))) atTop
      (𝓝 (∫ t in Icc 0 T, ∫ x, w x*|physicalCirculation (B t) x| ∂angularMeasure)) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hm : AEStronglyMeasurable (w : E 3 → ℝ) angularMeasure := (Lp.stronglyMeasurable w).aestronglyMeasurable
  obtain ⟨m,hL,h, _⟩ := solution_unsigned_mass_spacetime sol w hT
  have hμ := Measure.restrict_mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ hx => hx.1) (le_refl (volume : Measure ℝ))
  have hgraph : ∀ᵐ t ∂μ, CurlGraph G (B t) (J t) := ae_mono hμ sol.graph
  have hI : Integrable (fun t => ‖m t‖) μ := hL.norm.integrable (by norm_num)
  refine tendsto_integral_of_dominated_convergence (fun t => ‖m t‖) ?_ hI ?_ ?_
  · intro n
    have hcont : Continuous (fun b : Field => weightedMass angularMeasure (ε n) w (physicalCirculation b)) := by
      apply continuous_iff_continuousAt.mpr
      intro b
      obtain ⟨_,_,hf⟩ := physical_toroidal_mass_derivative (he n) hM hm hw b
      exact hf.continuousAt
    exact (hcont.comp_continuousOn (sol.continuous.mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ hx => hx.1))).aestronglyMeasurable measurableSet_Icc
  · intro n
    filter_upwards [ha,hgraph,h] with t ht hg hmt
    rw [hmt ht,Real.norm_eq_abs]
    let a := physicalCirculation (B t)
    have hi := (physical_unsigned_mass_current_bound hg ht w).1
    have hp : 0 ≤ weightedMass angularMeasure (ε n) w a := integral_nonneg_of_ae
      (hw.mono (fun x hx => mul_nonneg hx.1 (massDensity_bounds (he n) (a x)).1))
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    apply le_trans _ (le_abs_self _)
    apply integral_mono_ae (weightedMass_integrable (he n) hm hw a) hi
    filter_upwards [hw] with x hx using mul_le_mul_of_nonneg_left (massDensity_bounds (he n) (a x)).2.1 hx.1
  · filter_upwards [ha,hgraph] with t ht hg using physical_unsigned_mass_limit hg ht w he hlim

end Cowling.Weak
