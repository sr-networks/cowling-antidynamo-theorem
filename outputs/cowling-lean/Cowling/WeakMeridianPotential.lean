module

public import Cowling.WeakToroidalBalance
public import Cowling.WeakMeridian
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! A compact physical primitive in the squared cylindrical radius identifies
the radial weak curl of the potential on arbitrary smooth meridional test profiles. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

/-- Integration over a fixed compact interval preserves smooth dependence on a spatial parameter.
All derivative bounds are local in the parameter. -/
theorem smooth_compact_parameter_average {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : X × ℝ → Y} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : X => ∫ a in Icc (0 : ℝ) 1, F (x,a)) := by
  have step (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (f : X × ℝ → Z) (hf : ContDiff ℝ ∞ f) :
      ∃ d : X × ℝ → (X →L[ℝ] Z), ContDiff ℝ ∞ d ∧ ∀ x : X,
        HasFDerivAt (fun y : X => ∫ a in Icc (0 : ℝ) 1, f (y,a)) (∫ a in Icc (0 : ℝ) 1, d (x,a)) x := by
    let inc := ContinuousLinearMap.inl ℝ X ℝ
    let d := fun p : X × ℝ => (fderiv ℝ f p).comp inc
    have hd : ContDiff ℝ ∞ d := (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    refine ⟨d,hd,fun x => ?_⟩
    obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hd.continuous.continuousOn
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun (y : X) a => f (y,a))
      (F' := fun y a => d (y,a)) (bound := fun _ => M) (Metric.closedBall_mem_nhds x zero_lt_one)
    · exact Eventually.of_forall (fun y => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    · exact (hd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      exact fun y hy => hM (y,a) ⟨hy,ha⟩
    · exact (continuous_const (y := M)).integrableOn_Icc
    · filter_upwards with a y _
      have h : HasFDerivAt (fun z : X => (z,a)) inc y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const a y)
      exact (hf.differentiable (by simp) (y,a)).hasFDerivAt.comp y h
  have allOrders (n : ℕ) : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (f : X × ℝ → Z), ContDiff ℝ ∞ f → ContDiff ℝ n (fun y : X => ∫ a in Icc (0 : ℝ) 1, f (y,a)) := by
    induction n with
    | zero =>
      intro Z _ _ _ f hf
      obtain ⟨_,_,hd⟩ := step Z f hf
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt))
    | succ n ih =>
      intro Z _ _ _ f hf
      obtain ⟨d,hsm,hd⟩ := step Z f hf
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
      have he := funext (fun x => (hd x).fderiv)
      rw [he]; exact ih _ d hsm
  exact contDiff_infty.mpr (fun n => allOrders n Y F hF)

/-- The meridional average is smooth in both coordinates of the meridian plane. -/
theorem smooth_meridian_average {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : (ℝ × ℝ) × ℝ → Y} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => ∫ a in Icc (0 : ℝ) 1, F (x,a)) := smooth_compact_parameter_average hF

/-- The squared-radius primitive is smooth in both coordinates and its radial
derivative is the prescribed test throughout the meridian plane. -/
theorem smooth_meridian_primitive (R : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    let A := fun p : ℝ × ℝ => ∫ s in R..p.1, g (s,p.2)
    ContDiff ℝ ∞ A ∧ meridianD (1,0) A = g := by
  let F := fun p : (ℝ × ℝ) × ℝ => g ((p.1.1-R)*p.2+R,p.1.2)
  have hF : ContDiff ℝ ∞ F := hg.comp (show ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.1-R)*p.2+R,p.1.2)) by fun_prop)
  have hA : (fun p : ℝ × ℝ => ∫ s in R..p.1, g (s,p.2)) =
      fun p => (p.1-R)*(∫ s in Icc (0 : ℝ) 1, F (p,s)) := by
    funext p
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (fun s => g (s,p.2)) (p.1-R) R
    simpa [F,smul_eq_mul] using h.symm
  have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ s in R..p.1, g (s,p.2)) := hA ▸ ((contDiff_fst.sub contDiff_const).mul (smooth_meridian_average hF))
  refine ⟨hsm,funext (fun p => ?_)⟩
  rw [(meridianD_slices (hsm.differentiable (by simp) p)).1]
  have hc : Continuous (fun s => g (s,p.2)) := hg.continuous.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv

/-- A profile on squared radius and height defines an axially symmetric scalar
function on all physical space. -/
def meridianLift (g : ℝ × ℝ → ℝ) (x : E 3) := g (rhoSquared3 x,x 2)

/-- The three physical derivatives of a lifted profile remain regular on the axis. -/
theorem meridianLift_partial {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (x : E 3) :
    spatialPartial 0 (meridianLift g) x = 2*x 0*meridianLift (meridianD (1,0) g) x ∧
    spatialPartial 1 (meridianLift g) x = 2*x 1*meridianLift (meridianD (1,0) g) x ∧
    spatialPartial 2 (meridianLift g) x = meridianLift (meridianD (0,1) g) x := by
  have h := ((hg _).hasFDerivAt.comp x ((hasFDerivAt_radiusSquared x).prodMk
    (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).hasFDerivAt)).fderiv
  change fderiv ℝ (meridianLift g) x = _ at h
  simp only [spatialPartial,h,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    radiusDerivative,add_apply,smul_apply,EuclideanSpace.proj,EuclideanSpace.single]
  have sc (k : ℝ) : (k,(0:ℝ)) = k • ((1,0) : ℝ × ℝ) := by simp
  simp [meridianLift,meridianD]
  constructor
  · rw [sc (2*x 0),map_smul]; rfl
  · rw [sc (2*x 1),map_smul]; rfl

theorem meridian_mixed_partials {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (u v : ℝ × ℝ) :
    meridianD u (meridianD v g) = meridianD v (meridianD u g) := by
  funext x
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := hg.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  change fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fun y => fderiv ℝ g y u) x v
  simp only [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,
    ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact hs _ _

/-- Every compact smooth meridional profile has a smooth radial primitive whose
lift is compactly supported in physical space. It need not vanish at radius zero. -/
theorem compact_meridian_primitive {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ meridianD (1,0) A = g ∧ HasCompactSupport (meridianLift A) := by
  obtain ⟨M,hM⟩ := hk.isCompact.isBounded.exists_norm_le
  let R := max M 0+1
  have hR : M < R := by dsimp [R]; linarith [le_max_left M 0]
  let A := fun p : ℝ × ℝ => ∫ s in R..p.1, g (s,p.2)
  obtain ⟨hA,hd⟩ := smooth_meridian_primitive R hg
  refine ⟨A,hA,hd,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 3) (Real.sqrt (R+M^2)))
  intro x hx
  have hn : (∫ s in R..rhoSquared3 x, g (s,x 2)) ≠ 0 := hx
  have hnz : ∃ s ∈ uIcc R (rhoSquared3 x), g (s,x 2) ≠ 0 := by
    by_contra! h
    apply hn
    rw [←intervalIntegral.integral_zero (E := ℝ) (μ := volume) (a := R) (b := rhoSquared3 x)]
    exact intervalIntegral.integral_congr h
  obtain ⟨s,hs,hg'⟩ := hnz
  have hbd := hM (s,x 2) (subset_tsupport g hg')
  have hz : |x 2| ≤ M := (norm_snd_le (s,x 2)).trans hbd
  have hr : rhoSquared3 x ≤ R := by
    by_contra! h
    rw [uIcc_of_le h.le] at hs
    have hb : s ≤ M := (le_abs_self s).trans ((norm_fst_le (s,x 2)).trans hbd)
    linarith [hs.1]
  have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hz)).2 hz
  rw [sq_abs] at hsq
  rw [Metric.mem_closedBall,dist_zero_right,←Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  exact add_le_add hr hsq

/-- Solenoidality gives the radial curl identity for every jointly varying
smooth meridional test. The primitive construction works across every interface. -/
theorem radial_curl_from_axial_potential {B : Field} {w : ScalarField} (hdiv : Solenoidal B)
    (hw : ∀ φ : Test ℝ, (∫ x, w x*horizontalEuler φ x) = -(∫ x, B x 2*φ x))
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, horizontalMoment x (B x)*meridianLift g x) =
      ∫ x, w x*rhoSquared3 x*meridianLift (meridianD (0,1) g) x := by
  obtain ⟨A,hA,hd,hs⟩ := compact_meridian_primitive hg hk
  have hr : ContDiff ℝ ∞ rhoSquared3 := by unfold rhoSquared3; fun_prop
  let F : Test ℝ := ⟨meridianLift A,hA.comp (hr.prodMk (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).contDiff),hs,subset_univ _⟩
  let V := partialTest 2 F
  have hp x := meridianLift_partial (hA.differentiable (by simp)) x
  have hV : (V : E 3 → ℝ) = meridianLift (meridianD (0,1) A) := funext (fun x => (hp x).2.2)
  have hsm : ContDiff ℝ ∞ (meridianD (0,1) A) := (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hp' x := meridianLift_partial (hsm.differentiable (by simp)) x
  have hE (x) : horizontalEuler V x = 2*rhoSquared3 x*meridianLift (meridianD (0,1) g) x := by
    rw [horizontalEuler_apply]
    change x 0*spatialPartial 0 V x+x 1*spatialPartial 1 V x = _
    rw [hV,(hp' x).1,(hp' x).2.1,meridian_mixed_partials hA (1,0) (0,1),hd]
    unfold rhoSquared3; ring
  have hz : Integrable (fun x => B x 2*V x) := by
    apply (L2.integrable_inner (physicalComponent 2 B) (scalarTestField V)).congr
    filter_upwards [physicalComponent_ae 2 B,scalarTestField_ae V] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  have hG : Integrable (fun x => inner ℝ (B x) (gradient F x)) :=
    (L2.integrable_inner B (testField (gradTest F))).congr ((testField_eq_ae _).mono (fun x hx => congrArg (inner ℝ (B x)) hx))
  have hspl : (fun x => inner ℝ (B x) (gradient F x)-B x 2*V x) =
      fun x => 2*(horizontalMoment x (B x)*meridianLift g x) := by
    funext x
    rw [inner_eq_dot,dot,Fin.sum_univ_three]
    change B x 0*spatialPartial 0 (meridianLift A) x + B x 1*spatialPartial 1 (meridianLift A) x +
      B x 2*V x-B x 2*V x = _
    rw [(hp x).1,(hp x).2.1,hd]; unfold horizontalMoment; ring
  have h₁ := integral_sub hG hz
  rw [hspl,integral_const_mul,hdiv,zero_sub] at h₁
  have h₂ := hw V
  have hI : (fun x => w x*horizontalEuler V x) = fun x => 2*(w x*rhoSquared3 x*meridianLift (meridianD (0,1) g) x) := by
    funext x; rw [hE]; ring
  rw [hI,integral_const_mul] at h₂
  linarith

/-- At every nonnegative time the same bounded potential coefficient recovers
the vertical field in distributions and the radial field against arbitrary
smooth compact profiles of squared radius and height. -/
theorem solution_meridional_curl_tests {G : Set (E 3)} (hm : MeasurableSet G)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, ContinuousOn w (Ici 0) ∧ ∀ t ≥ 0, ‖w t‖ ≤ ‖B t‖ ∧
      (∀ φ : Test ℝ, (∫ x, w t x*horizontalEuler φ x) = -(∫ x, B t x 2*φ x)) ∧
      ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ x, horizontalMoment x (B t x)*meridianLift g x) =
          ∫ x, w t x*rhoSquared3 x*meridianLift (meridianD (0,1) g) x := by
  obtain ⟨w,hc,hw⟩ := solution_axial_potential sol
  exact ⟨w,hc,fun t ht => ⟨(hw t).1,(hw t).2,fun _ =>
    radial_curl_from_axial_potential (solution_vacuumInitial hm sol ht).1 (hw t).2⟩⟩

/-- On the closed curl space, the projected magnetic energy equals the physical
current paired with the recovered potential in the conductor. This equality
requires no regularity of the field traces at the interfaces. -/
theorem projected_poloidal_energy_identity {G : Set (E 3)} (geo : Geometry G) :
    ∃ L : Field →L[ℝ] ScalarField, ‖L‖ ≤ 1 ∧
      (∀ b ∈ physicalPoloidalSpace, ∀ τ : Test (E 3), inner ℝ b (testField τ) =
        inner ℝ (L b) (scalarTestField (angularTestMoment (curlTest τ)))) ∧
      ∀ B J : Field, CurlGraph G B J →
        ‖physicalPoloidalProjection B‖^2 =
        ∫ x in G, L (physicalPoloidalProjection B) x * toroidalAmplitude x (J x) := by
  obtain ⟨L,hL,hφ,hrep⟩ := exists_physical_poloidal_potential
  refine ⟨L,hL,hrep,?_⟩
  intro B J hg
  let a := G.indicator (fun x => toroidalAmplitude x (J x))
  obtain ⟨R,hR⟩ := geo.bounded.exists_norm_le
  have hm : MemLp a 2 volume := by
    have hJ (i : Fin 3) : Measurable (fun x => J x i) :=
      (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.measurable.comp (Lp.stronglyMeasurable J).measurable
    have ha : Measurable a := (((by fun_prop : Measurable fun x : E 3 => x 0).mul (hJ 1)).sub
      ((by fun_prop : Measurable fun x : E 3 => x 1).mul (hJ 0))).indicator geo.isOpen.measurableSet
    apply ((Lp.memLp J).norm.const_mul (2*max R 0)).mono' ha.aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ G
    · have hcoord (i : Fin 3) : |x i| ≤ max R 0 := ((PiLp.norm_apply_le x i).trans (hR x hx)).trans (le_max_left _ _)
      have hprod (i j : Fin 3) : |x i*J x j| ≤ max R 0*‖J x‖ := by
        rw [abs_mul]; exact mul_le_mul (hcoord i) (PiLp.norm_apply_le (J x) j) (abs_nonneg _) (le_max_right _ _)
      simp only [a,indicator_of_mem hx,Real.norm_eq_abs,toroidalAmplitude]
      exact (abs_sub _ _).trans (by linarith [hprod 0 1,hprod 1 0])
    · simp [a,hx,mul_nonneg (show (0:ℝ) ≤ 2*max R 0 by positivity) (norm_nonneg _)]
  let A := hm.toLp a
  have ha : A =ᵐ[volume] a := hm.coeFn_toLp
  have hj : a =ᵐ[volume] fun x => toroidalAmplitude x (J x) := by
    filter_upwards [(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hg.vacuum] with x hx
    by_cases h : x ∈ G
    · simp [a,h]
    · simp [a,h,hx h,toroidalAmplitude]
  have hc : IsClosed {b : Field | inner ℝ B b = inner ℝ A (L b)} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner L.continuous)
  have hpair (b : Field) (hb : b ∈ physicalPoloidalSpace) :
      inner ℝ B b = inner ℝ A (L b) := by
    apply closure_minimal _ hc hb
    rintro _ ⟨φ,rfl⟩
    change inner ℝ B (azimuthalCurlField φ) = inner ℝ A (L (azimuthalCurlField φ))
    rw [hφ,azimuthalCurlField,(curlGraph_iff_hilbert_tests.mp hg).2.1 (azimuthalTest φ),←integral_against_test,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.trans hj,scalarTestField_ae φ] with x h₁ h₂
    rw [azimuthalTest_pair,Real.inner_apply,h₁,h₂,mul_comm]
  have hproj : inner ℝ B (physicalPoloidalProjection B) = ‖physicalPoloidalProjection B‖^2 := by
    rw [real_inner_comm]
    exact physicalPoloidalSpace.re_inner_starProjection_eq_normSq B
  have hmem : physicalPoloidalProjection B ∈ physicalPoloidalSpace := (physicalPoloidalSpace.orthogonalProjectionOnto B).property
  rw [←hproj,hpair (physicalPoloidalProjection B) hmem,L2.inner_def,
    ←integral_indicator geo.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [Real.inner_apply,hx]
  by_cases h : x ∈ G <;> simp [a,h,mul_comm]

end Cowling.Weak
