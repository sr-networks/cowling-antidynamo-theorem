module

public import Cowling.WeakToroidalJoule

@[expose] public section

/-! Half of the physical meridional dissipation absorbs transport of the toroidal
field. The remaining curvature defect has a vanishing time-integrable majorant. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

/-- The difference between the unsigned mass and its smooth regularization
dominates the error left by absorbing the toroidal drift. -/
theorem curvature_defect_le_mass_gap {ε : ℝ} (he : 0 < ε) (r : ℝ) :
    r^2*massCurvature ε r ≤ |r|-massDensity ε r := by
  let s := Real.sqrt (r^2+ε^2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s^2 = r^2+ε^2 := Real.sq_sqrt (by positivity)
  have h₁ : |r| ≤ s := (sq_le_sq₀ (abs_nonneg _) hs.le).mp (by rw [sq_abs,hsq]; linarith [sq_nonneg ε])
  have h₂ : ε ≤ s := (sq_le_sq₀ he.le hs.le).mp (by rw [hsq]; linarith [sq_nonneg r])
  have h₄ : |r|+ε+s ≤ 3*s := by linarith
  have h₅ : |r| *ε ≤ s^2/2 := by nlinarith only [sq_nonneg (|r|-ε),hsq,sq_abs r]
  have h₆ := mul_le_mul h₅ h₄ (by positivity : 0 ≤ |r|+ε+s) (by positivity : 0 ≤ s^2/2)
  have h₇ : |r| *ε*(|r|+ε+s) ≤ 2*s^3 := by nlinarith only [h₆,pow_pos hs 3]
  have hid : (|r|+ε-s)*(|r|+ε+s) = 2*|r| *ε := by nlinarith only [hsq,sq_abs r]
  have hpos : 0 < |r|+ε+s := by positivity
  change r^2*(ε^2/s^3) ≤ |r|-(s-ε)
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hs 3)).mpr
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith only [mul_le_mul_of_nonneg_left h₇ (mul_nonneg (abs_nonneg r) he.le),
    congrArg (fun a => a*s^3) hid,congrArg (fun a => a*ε^2*(|r|+ε+s)) (sq_abs r)]

/-- The transport of the toroidal part is absorbed pointwise. The two terms that
still require spatial integration by parts are the meridional-field forcing and
the term containing the gradient of the weight. -/
theorem toroidal_power_absorb_transport {ε η η₀ V w : ℝ} (he : 0 < ε) (hη : 0 < η₀) (hη' : η₀ ≤ η)
    (hw : 0 ≤ w) (gr v x b j : E 3) (hv : ‖v‖ ≤ V) :
    let A := toroidalAmplitude x b
    let jm := j-azimuthalPart x j
    let bφ := azimuthalPart x b
    let T := toroidalTestValue ε x b
    let K := toroidalTestCurrent ε x b j
    inner ℝ (cross3 v b-η • j) (w • K+cross3 gr T) + (η₀/2)*w*massCurvature ε A*‖jm‖^2 ≤
      w*massCurvature ε A*inner ℝ (cross3 v (b-bφ)) jm +
      inner ℝ (cross3 v b-η • j) (cross3 gr T) + (V^2/(2*η₀))*w*(rhoSquared3 x)⁻¹*(A^2*massCurvature ε A) := by
  dsimp only
  let jm := j-azimuthalPart x j
  let a := azimuthalPart x b
  let k := massCurvature ε (toroidalAmplitude x b)
  have hc : 0 ≤ k := by unfold k massCurvature; positivity
  have h := pointwise_emf_garding v a jm hη hη' hv
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,azimuthalPart_norm_sq] at h
  have hc₁ : cross3 v (b-a) = cross3 v b-cross3 v a := by ext i; fin_cases i <;> simp [cross3] <;> ring
  rw [toroidal_power_split he w η gr v x b j,hc₁,show inner ℝ (cross3 v b-cross3 v a) jm = inner ℝ (cross3 v b) jm-inner ℝ (cross3 v a) jm by rw [inner_sub_left]]
  change w*inner ℝ (cross3 v b) (k • jm) + _ - η*w*k*‖jm‖^2+(η₀/2)*w*k*‖jm‖^2 ≤
    w*k*(inner ℝ (cross3 v b) jm-inner ℝ (cross3 v a) jm) + _ + (V^2/(2*η₀))*w*(rhoSquared3 x)⁻¹*((toroidalAmplitude x b)^2*k)
  rw [real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hw hc)]

/-- The scalar defect is integrable and bounded by the difference of the two
physical masses wherever the field has a finite-energy axisymmetric graph current. -/
theorem physical_curvature_defect_bound {G : Set (E 3)} {b j : Field} (hg : CurlGraph G b j) (ha : Axisymmetric b)
    (w : ScalarField) {M ε : ℝ} (he : 0 < ε) (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ w x ∧ w x ≤ M) :
    let A := physicalCirculation b
    let f := fun x => w x*((A x)^2*massCurvature ε (A x))
    Integrable f angularMeasure ∧ 0 ≤ ∫ x, f x ∂angularMeasure ∧
      (∫ x, f x ∂angularMeasure) ≤ (∫ x, w x*|A x| ∂angularMeasure)-weightedMass angularMeasure ε w A := by
  let A := physicalCirculation b
  have hu := (physical_unsigned_mass_current_bound hg ha w).1
  have hm := weightedMass_integrable he (Lp.stronglyMeasurable w).aestronglyMeasurable hw A
  have hc : Continuous (fun y => y^2*massCurvature ε y) := by unfold massCurvature; fun_prop (disch := intros; positivity)
  have hz : ∀ᵐ x ∂angularMeasure, 0 ≤ w x*((A x)^2*massCurvature ε (A x)) :=
    hw.mono (fun x h => mul_nonneg h.1 (by unfold massCurvature; positivity))
  have hle : ∀ᵐ x ∂angularMeasure, w x*((A x)^2*massCurvature ε (A x)) ≤ w x*|A x|-w x*massDensity ε (A x) := by
    filter_upwards [hw] with x h using (mul_le_mul_of_nonneg_left (curvature_defect_le_mass_gap he (A x)) h.1).trans_eq (mul_sub ..)
  have hi := (hu.sub hm).mono' ((Lp.stronglyMeasurable w).aestronglyMeasurable.mul (hc.comp_aestronglyMeasurable (Lp.memLp A).aestronglyMeasurable))
    ((hz.and hle).mono (fun x h => by simpa only [Pi.mul_apply,Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2))
  refine ⟨hi,integral_nonneg_of_ae hz,?_⟩
  rw [weightedMass,←integral_sub hu hm]
  exact integral_mono_ae hi (hu.sub hm) hle

/-- For fixed regularization the physical curvature defect is a continuous function
of the magnetic field in its energy norm. -/
theorem physical_curvature_mass_continuous {ε M : ℝ} (he : 0 < ε) (w : E 3 → ℝ) (hm : Measurable w)
    (hw : ∀ x, |w x| ≤ M) :
    Continuous (fun b : Field => ∫ x, w x*((physicalCirculation b x)^2*massCurvature ε (physicalCirculation b x)) ∂angularMeasure) := by
  let Z : Field → Field := boundedFieldProduct w hm hw
  have hZ : Continuous Z := by
    apply LipschitzWith.continuous (K := ⟨M,(abs_nonneg _).trans (hw 0)⟩)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro b f; rw [dist_eq_norm,dist_eq_norm]
    exact boundedFieldProduct_diff w hm hw b f
  let hc := (mass_multipliers he).2
  let C := fun b : Field => circulationProduct (massCurvature ε) hc.1 hc.2 b (azimuthalProjection b)
  let pair := fun b : Field => (b,azimuthalProjection b)
  have hp : Continuous pair := continuous_id.prodMk azimuthalProjection.continuous
  have hC : Continuous C := by
    change Continuous ((fun p : Field × Field => circulationProduct (massCurvature ε) hc.1 hc.2 p.1 p.2) ∘ pair)
    exact (circulationProduct_continuous (massCurvature ε) hc.1 hc.2).comp hp
  apply (azimuthalProjection.continuous.inner (hZ.comp hC)).congr
  intro b
  rw [L2.inner_def,angularMeasure_integral]
  apply integral_congr_ae
  filter_upwards [boundedFieldProduct_ae w hm hw (C b),
    boundedFieldProduct_ae _ (hc.1.measurable.comp (toroidalAmplitude_measurable b))
      (fun x => hc.2 (toroidalAmplitude x (b x))) (azimuthalProjection b),
    azimuthalProjection_ae b,angularMeasure_ae_iff.mp (circulationField_ae b)] with x hz hcx hax hA
  change Z (C b) x = _ at hz
  change C b x = massCurvature ε (toroidalAmplitude x (b x)) • (azimuthalProjection b x) at hcx
  change physicalCirculation b x = _ at hA
  change inner ℝ (azimuthalProjection b x) ((Z (C b)) x) = _
  rw [hz,hcx,hax,hA,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,azimuthalPart_norm_sq,smul_eq_mul]
  ring

/-- The drift absorption error for the original weak solution tends to zero in
local time integrals. Spatial and temporal integrability are included in the proof. -/
theorem solution_curvature_defect_time_limit {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (h₀ : Axisymmetric (B 0)) (w : E 3 → ℝ)
    (hm : Measurable w) {M T : ℝ} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) (hi : MemLp w 2 volume) (hT : 0 < T)
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    let d := fun n r => ∫ x, w x*((physicalCirculation (B r) x)^2*massCurvature (ε n) (physicalCirculation (B r) x)) ∂angularMeasure
    (∀ n, IntegrableOn (d n) (Icc 0 T)) ∧ Tendsto (fun n => ∫ r in Icc 0 T, d n r) atTop (𝓝 0) := by
  let W := hi.toLp w
  let μ := volume.restrict (Icc (0:ℝ) T)
  let A := fun r => physicalCirculation (B r)
  let d := fun n r => ∫ x, w x*((A r x)^2*massCurvature (ε n) (A r x)) ∂angularMeasure
  let m := fun n r => weightedMass angularMeasure (ε n) W (A r)
  have ha (r : ℝ) (hr : r ∈ Icc 0 T) := solution_preserves_initial_symmetry geo hη hη₁ hL hc sol h₀ hr.1
  have ha' : ∀ᵐ r ∂μ, Axisymmetric (B r) := ae_restrict_of_forall_mem measurableSet_Icc ha
  have hg : ∀ᵐ r ∂μ, CurlGraph G (B r) (J r) :=
    ae_mono (Measure.restrict_mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ h => h.1) (le_refl volume)) sol.graph
  have hwa : W =ᵐ[angularMeasure] w := angularMeasure_absolutelyContinuous.ae_le hi.coeFn_toLp
  have hW : ∀ᵐ x ∂angularMeasure, 0 ≤ W x ∧ W x ≤ M := by filter_upwards [hwa] with x hx; rw [hx]; exact hw x
  obtain ⟨v,hv,hv',_⟩ := solution_unsigned_mass_spacetime sol W hT
  have hiv : Integrable v μ := hv.integrable (by norm_num)
  have hmt (n) : ContinuousOn (m n) (Icc 0 T) := by
    have hcont : Continuous (fun b : Field => weightedMass angularMeasure (ε n) W (physicalCirculation b)) := by
      apply continuous_iff_continuousAt.mpr; intro b
      obtain ⟨_,_,h⟩ := physical_toroidal_mass_derivative (he n) (show 0 ≤ M from (hw 0).1.trans (hw 0).2)
        (Lp.stronglyMeasurable W).aestronglyMeasurable hW b
      exact h.continuousAt
    exact hcont.comp_continuousOn (sol.continuous.mono (fun _ h => h.1))
  have hd (n) : ContinuousOn (d n) (Icc 0 T) := (physical_curvature_mass_continuous (he n) w hm
    (fun x => (abs_of_nonneg (hw x).1).symm ▸ (hw x).2)).comp_continuousOn (sol.continuous.mono (fun _ h => h.1))
  have hdi (n) : Integrable (d n) μ := (hd n).integrableOn_Icc
  have hmi (n) : Integrable (m n) μ := (hmt n).integrableOn_Icc
  have hn (n) : ∀ᵐ r ∂μ, 0 ≤ d n r ∧ d n r ≤ v r-m n r := by
    filter_upwards [hg,ha',hv'] with r hr har hvr
    have hh := (physical_curvature_defect_bound hr har W (he n) hW).2
    have heq : (∫ x, W x*((A r x)^2*massCurvature (ε n) (A r x)) ∂angularMeasure) = d n r :=
      integral_congr_ae (hwa.mono (fun x h => congrArg (fun z => z*((A r x)^2*massCurvature (ε n) (A r x))) h))
    simpa only [←heq,hvr har,m,A] using hh
  have hvint : (∫ r, v r ∂μ) = ∫ r, ∫ x, W x*|A r x| ∂angularMeasure ∂μ :=
    integral_congr_ae ((hv'.and ha').mono (fun _ h => h.1 h.2))
  have hgap := (tendsto_const_nhds (x := ∫ r, v r ∂μ)).sub
    (solution_unsigned_mass_time_limit sol W ((hw 0).1.trans (hw 0).2) hT hW ha' he hlim)
  rw [←hvint,sub_self] at hgap
  refine ⟨hdi,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap ?_ ?_⟩
  · exact Eventually.of_forall (fun n => integral_nonneg_of_ae ((hn n).mono (fun _ h => h.1)))
  · apply Eventually.of_forall; intro n
    rw [←integral_sub hiv (hmi n)]
    exact integral_mono_ae (hdi n) (hiv.sub (hmi n)) ((hn n).mono (fun _ h => h.2))

/-- For the actual conductor the residual on the right of the transport absorption
estimate tends to zero in local time integrals without excluding an interface or the axis. -/
theorem solution_conductor_drift_defect {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    (hw : ∀ᵐ x ∂volume.restrict G, 0 ≤ W.value x) {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L)
    {c : Coefficients} (hc : Admissible G c η₀ η₁ L) {B J : ℝ → Field} (sol : Solution G c B J)
    (h₀ : Axisymmetric (B 0)) {T : ℝ} (hT : 0 < T) {ε : ℕ → ℝ}
    (he : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    let D := fun n r => ∫ x in G, W.value x*massCurvature (ε n) (toroidalAmplitude x (B r x))*‖azimuthalPart x (B r x)‖^2
    (∀ n, IntegrableOn (D n) (Icc 0 T)) ∧ Tendsto (fun n => ∫ r in Icc 0 T, D n r) atTop (𝓝 0) := by
  let w := G.indicator (fun x => max (W.value x) 0)
  have hm : Measurable w := (W.value_measurable.max measurable_const).indicator geo.isOpen.measurableSet
  have hW := (abs_nonneg _).trans (W.value_bound 0)
  have hb (x) : 0 ≤ w x ∧ w x ≤ W.bound := by
    by_cases h : x ∈ G
    · simpa only [w,indicator_of_mem h] using And.intro (le_max_right (W.value x) 0)
        (max_le ((le_abs_self _).trans (W.value_bound x)) hW)
    · simpa [w,h] using hW
  have hfinite : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact geo.bounded.measure_lt_top⟩
  have hi : MemLp w 2 volume := (memLp_indicator_iff_restrict geo.isOpen.measurableSet.nullMeasurableSet).mpr
    (MemLp.of_bound (W.value_measurable.max measurable_const).aestronglyMeasurable W.bound
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (W.value_bound x)) hW)))
  have h := solution_curvature_defect_time_limit geo hη hη₁ hL hc sol h₀ w hm hb hi hT he hlim
  have hid (n : ℕ) (r : ℝ) :
      (∫ x, w x*((physicalCirculation (B r) x)^2*massCurvature (ε n) (physicalCirculation (B r) x)) ∂angularMeasure) =
      ∫ x in G, W.value x*massCurvature (ε n) (toroidalAmplitude x (B r x))*‖azimuthalPart x (B r x)‖^2 := by
    rw [angularMeasure_integral,←integral_indicator geo.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [angularMeasure_ae_iff.mp (circulationField_ae (B r)),(ae_restrict_iff' geo.isOpen.measurableSet).mp hw] with x hx h₀
    change physicalCirculation (B r) x = _ at hx
    by_cases hg : x ∈ G
    · simp only [w,hx,smul_eq_mul,indicator_of_mem hg,max_eq_left (h₀ hg),azimuthalPart_norm_sq]; ring
    · simp [w,hg]
  simpa only [hid] using h

end Cowling.Weak
