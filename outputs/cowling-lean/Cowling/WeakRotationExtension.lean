module
public import Cowling.WeakNonlinearRotation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The weak curl product rule holds on the whole physical energy graph for
a bounded multiplier with bounded weak gradient. -/
theorem weighted_weak_curl_pair {G U : Set (E 3)} (Q : ToroidalTestWeight U) {F K : Field}
    (hg : CurlGraph G F K) (X : Test (E 3)) :
    (∫ x, inner ℝ (weightProduct Q F x) (curl3 X x)) =
      ∫ x, inner ℝ ((weightProduct Q K+weightCross Q F) x) (X x) := by
  let S := {p : Field × Field | inner ℝ (weightProduct Q p.1) (testField (curlTest X)) =
      inner ℝ (weightProduct Q p.2+weightCross Q p.1) (testField X)}
  have hc : IsClosed S := isClosed_eq (((weightProduct_continuous Q).comp continuous_fst).inner continuous_const)
    ((((weightProduct_continuous Q).comp continuous_snd).add ((weightCross_continuous Q).comp continuous_fst)).inner continuous_const)
  suffices h : (F,K) ∈ S by
    simpa only [S,mem_ofPred_eq,←integral_against_test,curlTest_apply] using h
  apply hc.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨a,ha,hF⟩ := smoothField_approximation_radius F (half_pos he)
  obtain ⟨b,hb,hK⟩ := smoothField_approximation_radius K (half_pos he)
  obtain ⟨κ,hd,hk,hp,hI,hS,_⟩ := exists_radial_kernel _ (lt_min ha hb)
  obtain ⟨hf,hf'⟩ := hF κ hd hk hp hI (hS.trans (Metric.ball_subset_ball (min_le_left ..)))
  obtain ⟨hj,hj'⟩ := hK κ hd hk hp hI (hS.trans (Metric.ball_subset_ball (min_le_right ..)))
  have hc' := smoothField_curl hg hd hk
  have hl := hj.coeFn_toLp.trans (Filter.Eventually.of_forall (fun x => (hc' x).symm))
  have hsm : ContDiff ℝ ∞ (smoothField κ F) := hk.contDiff_convolution_right _ ((Lp.memLp F).locallyIntegrable (by norm_num)) hd
  refine ⟨(hf.toLp _,hj.toLp _),?_,?_⟩
  · change inner ℝ _ _ = _
    rw [←integral_against_test,←integral_against_test]
    exact weighted_smooth_curl_pair Q hsm hf.coeFn_toLp hl X
  · rw [dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt (hf'.trans_lt (half_lt_self he)) (hj'.trans_lt (half_lt_self he))

/-- A bounded rotationally invariant cutoff can be taken equal to one near
the entire conductor and every off-axis cavity. -/
theorem rotation_domain_cutoff {U : Set (E 3)} (hb : Bornology.IsBounded U) :
    ∃ θ : Test ℝ, (∀ x, inner ℝ (rotationGenerator x) (gradient θ x) = 0) ∧
      ∀ x ∈ U, θ x = 1 ∧ gradient θ x = 0 := by
  obtain ⟨R,hR,hB⟩ := (hb.isCompact_closure.image squareCoordinates_continuous).isBounded.exists_pos_norm_le
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨R+1,R+2,by linarith,by linarith⟩
  let θ := physicalProfileTest β.contDiff β.hasCompactSupport
  have hβ : ContDiff ℝ ∞ (β : ℝ × ℝ → ℝ) := β.contDiff
  have hp := meridianLift_partial (hβ.differentiable (by simp))
  refine ⟨θ,?_,?_⟩
  · intro x; rw [inner_eq_dot,dot,Fin.sum_univ_three]
    change -x 1*spatialPartial 0 (meridianLift β) x+x 0*spatialPartial 1 (meridianLift β) x+0*_ = 0
    rw [(hp x).1,(hp x).2.1]; ring
  · intro x hx
    have ht : squareCoordinates x ∈ Metric.ball (0 : ℝ × ℝ) (R+1) := by
      rw [Metric.mem_ball,dist_zero_right]; linarith only [hB _ (mem_image_of_mem _ (subset_closure hx))]
    have he : (θ : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [squareCoordinates_continuous.continuousAt (Metric.isOpen_ball.mem_nhds ht)] with y hy
      exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    exact ⟨he.self_of_nhds,by ext i; simp [gradient,spatialPartial,he.fderiv_eq]⟩

theorem cross_weight_rotation (x f g m : E 3) (h : inner ℝ g (unitCavityField x) = 0) :
    inner ℝ (cross3 g f) (cross3 (rotationGenerator x) m) =
      -(toroidalAmplitude x f*inner ℝ m g) := by
  have hr : rotationGenerator x = rhoSquared3 x • unitCavityField x := by
    by_cases hz : rhoSquared3 x = 0
    · have hxy : x 0 = 0 ∧ x 1 = 0 := by unfold rhoSquared3 at hz; exact ⟨by nlinarith only [hz,sq_nonneg (x 1)],by nlinarith only [hz,sq_nonneg (x 0)]⟩
      ext i; fin_cases i <;> simp [rotationGenerator,hz,hxy.1,hxy.2]
    · ext i; fin_cases i <;> simp [rotationGenerator,unitCavityField]; all_goals field_simp
  have hh : inner ℝ g (rotationGenerator x) = 0 := by rw [hr,real_inner_smul_right,h,mul_zero]
  have he : inner ℝ (cross3 g f) (cross3 (rotationGenerator x) m) =
      inner ℝ g (rotationGenerator x)*inner ℝ f m-toroidalAmplitude x f*inner ℝ m g := by
    simp [inner_eq_dot,dot,Fin.sum_univ_three,cross3,rotationGenerator,toroidalAmplitude]; ring
  rw [he,hh,zero_mul,zero_sub]

/-- A bounded global weak angular velocity yields the exact nonlinear rotation
identity. The product rule differentiates the extension in space only. -/
theorem weak_rotation_bulk {G U : Set (E 3)} (geo : Geometry G) (Q : ToroidalTestWeight univ)
    {F K m : Field} (hg : CurlGraph G F K) (ha : Axisymmetric m) (hd : Solenoidal m)
    (hb : Bornology.IsBounded U) (hG : G ⊆ U)
    (hF : ∀ᵐ x ∂volume, x ∉ U → F x = 0) :
    (∫ x in G, inner ℝ (K x) (Q.value x • cross3 (rotationGenerator x) (m x))) =
      ∫ x, toroidalAmplitude x (F x)*rotationSource m Q.grad x := by
  obtain ⟨θ,hθ,hcut⟩ := rotation_domain_cutoff hb
  let V := weightProduct Q F
  let A := weightProduct Q K
  let Z := weightCross Q F
  let P := fun (k : Field) (x : E 3) => inner ℝ (k x) (θ x • cross3 (rotationGenerator x) (m x))
  have hi (k : Field) : Integrable (P k) := by
    obtain ⟨hm,_⟩ := rotation_dual_fields θ F k
    apply (L2.integrable_inner (𝕜 := ℝ) m (hm.toLp _)).congr
    filter_upwards [hm.coeFn_toLp] with x hx; rw [hx,rotation_dual_pair]
  have hz := rotation_graph_identity (weighted_weak_curl_pair Q hg) ha hd θ hθ
  have hzero : (∫ x, toroidalAmplitude x (V x)*inner ℝ (m x) (gradient θ x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hF,weightProduct_ae Q F] with x hx hv
    change V x = _ at hv
    change _ = (0:ℝ)
    by_cases hu : x ∈ U
    · simp [(hcut x hu).2]
    · simp [hv,hx hu,toroidalAmplitude]
  have hsplit : (∫ x, P (A+Z) x) = (∫ x, P A x)+(∫ x, P Z x) := by
    rw [←integral_add (hi A) (hi Z)]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_add A Z] with x hx
    change inner ℝ ((A+Z) x) _ = _; rw [hx,Pi.add_apply,inner_add_left]
  change (∫ x, P (A+Z) x) = _ at hz
  rw [hsplit,hzero] at hz
  have hleft : (∫ x, P A x) = ∫ x in G, inner ℝ (K x) (Q.value x • cross3 (rotationGenerator x) (m x)) := by
    rw [←integral_indicator geo.isOpen.measurableSet]; apply integral_congr_ae
    filter_upwards [weightProduct_ae Q K,(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hg.vacuum] with x hx hv
    change A x = _ at hx
    by_cases h : x ∈ G
    · simp [P,hx,h,(hcut x (hG h)).1,real_inner_smul_left,real_inner_smul_right]
    · simp [P,hx,h,hv h]
  have hright : (∫ x, P Z x) = -(∫ x, toroidalAmplitude x (F x)*rotationSource m Q.grad x) := by
    rw [←integral_neg]; apply integral_congr_ae
    filter_upwards [weightCross_ae Q F,hF,Q.angular] with x hx hv hq
    change Z x = _ at hx
    by_cases h : x ∈ U
    · simp [P,hx,(hcut x h).1,cross_weight_rotation x (F x) (Q.grad x) (m x) hq,rotationSource]
    · have hc : cross3 (Q.grad x) 0 = 0 := by ext i; fin_cases i <;> simp [cross3]
      simp [P,hx,hv h,hc,toroidalAmplitude]
  linarith only [hz,hleft,hright]

/-- For a bounded weak extension of angular velocity the original nonlinear
rotation term splits exactly on every good time slice. The extension may have
only distributional first derivatives and may vary arbitrarily with time. -/
theorem solution_weak_extension_rotation_split {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (Q : ToroidalTestWeight univ),
      (∀ᵐ x ∂volume.restrict G, c.omega (t,x) = Q.value x) →
      ∀ (W : ToroidalTestWeight G) (R : Set (E 3) → ℝ),
      (∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D) →
      ∀ {ε : ℝ} (he : 0 < ε),
        let m := meridionalProjection (B t)
        (∫ x in G, inner ℝ (weightedToroidalCurrent W he (B t) (J t) x)
          (c.omega (t,x) • cross3 (rotationGenerator x) (B t x))) =
          (∫ x in G, (W.value x*massSlope ε (toroidalAmplitude x (B t x)))*rotationSource m Q.grad x)+
            ∑ D ∈ geo.finiteVacuum.toFinset, cavityTestCoefficient ε R (B t) D*(∫ x in D, rotationSource m Q.grad x) := by
  classical
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with t hg ht
  have hrot := solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht
  let m := meridionalProjection (B t)
  have hm : Axisymmetric m := axisymmetric_meridional_projection hrot
  intro Q hQ W R hR ε he
  let F := weightedToroidalTest W he (B t)
  let K := weightedToroidalCurrent W he (B t) (J t)
  let U := G ∪ ⋃ D ∈ toroidalCavities geo, D
  have hcomp {D} (h : D ∈ toroidalCavities geo) := (mem_toroidalCavities geo).mp h
  have hb : Bornology.IsBounded U := geo.bounded.union ((Bornology.isBounded_biUnion_finset _).mpr (fun D h => (hcomp h).2.1))
  have hU : IsOpen U := geo.isOpen.union (isOpen_biUnion (fun D h => (vacuumComponent_open_disjoint (hcomp h).1).1))
  have hmode (D) (hD : D ∈ vacuumComponents G) := solution_all_vacuum_test_values geo W he R hR sol ht hrot hD
  have hF : ∀ᵐ x ∂volume, x ∉ U → F x = 0 := by
    apply cavity_union_support geo
    intro D hD hn; apply (ae_restrict_iff' (vacuumComponent_open_disjoint hD).1.measurableSet).mp
    simpa only [CarriesMode,cavityTestCoefficient,ite_eq_right hn,zero_smul,F] using hmode D hD
  have hh := weak_rotation_bulk geo Q (weighted_nonlinear_toroidal_graph W he hg hrot) hm
    (axisymmetric_component_graphs hg hrot).2.solenoidal hb subset_union_left hF
  let A := fun x => toroidalAmplitude x (F x)
  let ψ := fun x => W.value x*massSlope ε (toroidalAmplitude x (B t x))
  have heq : A =ᵐ[volume] ψ := by
    filter_upwards [weightedToroidalTest_ae W he (B t),radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)]
      with x hx hy
    have hr : 0 < Real.sqrt (rhoSquared3 x) := hy
    change F x = _ at hx
    dsimp only [A,ψ]; rw [hx,circulation_of_mode (Real.sqrt_pos.mp hr).ne']
  let f := fun x => rotationSource m Q.grad x
  have hi : Integrable (fun x => A x*f x) := by
    let : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
    have hf := (rotation_integral_estimate m Q.grad_measurable.aestronglyMeasurable (ae_of_all _ Q.grad_bound)
      (((Lp.memLp m).restrict U).norm.integrable (by norm_num))).1
    have hw : ∀ᵐ x ∂volume.restrict U, |A x| ≤ W.bound := by
      filter_upwards [ae_restrict_of_ae (s := U) heq] with x hx
      rw [hx,show ψ x = _ from rfl,abs_mul]
      exact (mul_le_mul_of_nonneg_left (massSlope_bounds he _).1 (abs_nonneg _)).trans
        (by simpa using W.value_bound x)
    have hint : Integrable (U.indicator (fun x => A x*f x)) := (integrable_indicator_iff hU.measurableSet).mpr
      (hf.bdd_mul (toroidalAmplitude_measurable F).aestronglyMeasurable hw)
    apply hint.congr
    filter_upwards [hF] with x hx
    by_cases h : x ∈ U
    · exact indicator_of_mem h _
    · simp [h,A,hx h,toroidalAmplitude]
  have hleft : (∫ x in G, inner ℝ (K x) (c.omega (t,x) • cross3 (rotationGenerator x) (B t x))) =
      ∫ x in G, inner ℝ (K x) (Q.value x • cross3 (rotationGenerator x) (m x)) := by
    apply integral_congr_ae
    filter_upwards [hQ,ae_restrict_of_ae (s := G) (meridionalProjection_ae (B t))] with x ho hx
    change m x = _ at hx
    rw [ho,hx]; congr 2; exact generator_cross_meridional ..
  change _ = (∫ x in G, ψ x*f x)+_
  rw [hleft,hh,integral_all_vacuum_components geo hi]
  congr 1
  · exact integral_congr_ae ((ae_restrict_of_ae (s := G) heq).mono (fun x hx => congrArg (·*f x) hx))
  · apply Finset.sum_congr rfl
    intro D hD; rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hmode D (geo.finiteVacuum.mem_toFinset.mp hD),ae_restrict_of_ae (s := D)
      (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hx hy
    have hr : 0 < Real.sqrt (rhoSquared3 x) := hy
    change F x = _ at hx
    dsimp only [A]; rw [hx,circulation_of_mode (Real.sqrt_pos.mp hr).ne']

/-- The signed flux computed in a cavity from a weak extension agrees with
the conductor integral using a smooth lift of the unit value on that cavity. -/
theorem rotationNode_weak_extension {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    {m : Field} (ha : Axisymmetric m) (hd : Solenoidal m) (Q : ToroidalTestWeight univ) (χ : Test ℝ)
    (hχ : ∀ S ∈ vacuumComponents G, ∀ x ∈ S, χ x = if S = D then 1 else 0) :
    rotationNode G Q.value Q.grad m χ = ∫ x in D, rotationSource m Q.grad x := by
  classical
  let V := fun x => Q.value x • gradient χ x+χ x • Q.grad x
  have hχlp : MemLp (χ : E 3 → ℝ) 2 volume := χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hA := boundedFieldProduct_ae Q.value Q.value_measurable Q.value_bound (testField (gradTest χ))
  have h₁ : MemLp (fun x => Q.value x • gradient χ x) 2 volume := (Lp.memLp _).ae_eq
    (hA.trans ((testField_eq_ae (gradTest χ)).mono (fun x hx => congrArg (Q.value x • ·) hx)))
  have h₂ : MemLp (fun x => χ x • Q.grad x) 2 volume := by
    apply (hχlp.norm.const_mul Q.bound).mono' (χ.contDiff.continuous.aestronglyMeasurable.smul Q.grad_measurable.aestronglyMeasurable)
    filter_upwards with x
    change ‖χ x • Q.grad x‖ ≤ Q.bound*‖χ x‖
    rw [norm_smul,mul_comm Q.bound]
    exact mul_le_mul_of_nonneg_left (Q.grad_bound x) (norm_nonneg _)
  have hV : MemLp V 2 volume := h₁.add h₂
  let v := hV.toLp V
  have hin (u : Field) (f : E 3 → E 3) (he : u =ᵐ[volume] f) :
      inner ℝ u v = ∫ x, inner ℝ (f x) (V x) := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp,he] with x hx hy; change v x = _ at hx; rw [hx,hy]
  have hs : inner ℝ m v = 0 := by
    let S := {u : Field | inner ℝ u v = 0}
    have hc : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) continuous_const
    change m ∈ S
    apply hc.closure_eq.subset
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨f,hm,hsm,_,hdiv,hb⟩ := smooth_solenoidal_approximation m ha hd he
    refine ⟨hm.toLp f,?_,by rwa [dist_comm,dist_eq_norm]⟩
    let X : Test (E 3) := ⟨fun x => χ x • f x,χ.contDiff.smul hsm,χ.hasCompactSupport.smul_right,subset_univ _⟩
    have h := Q.weakGradient X
    have heq (x) : divergence X x = inner ℝ (f x) (gradient χ x) := by
      change divergence (fun y => χ y • f y) x = _
      simpa only [hdiv,mul_zero,add_zero] using (divergence_test_products (hsm.differentiable (by simp)) χ 0 x).1
    change inner ℝ (hm.toLp f) v = 0
    rw [hin _ f hm.coeFn_toLp]
    have hi {A : E 3 → E 3} (hA : MemLp A 2 volume) : Integrable (fun x => inner ℝ (f x) (A x)) := by
      apply (L2.integrable_inner (𝕜 := ℝ) (hm.toLp f) (hA.toLp A)).congr
      filter_upwards [hm.coeFn_toLp,hA.coeFn_toLp] with x hx hy; rw [hx,hy]
    simp only [V,inner_add_right,integral_add (hi h₁) (hi h₂)]
    simp only [real_inner_smul_right]
    change (∫ x, Q.value x*divergence X x) = -(∫ x, inner ℝ (Q.grad x) (χ x • f x)) at h
    have hsym (x) : inner ℝ (Q.grad x) (f x) = inner ℝ (f x) (Q.grad x) := real_inner_comm ..
    simp only [heq,real_inner_smul_right,hsym] at h
    linarith only [h]
  let f := fun x => inner ℝ (m x) (V x)
  have hi : Integrable f := (L2.integrable_inner (𝕜 := ℝ) m v).congr
    (hV.coeFn_toLp.mono (fun x hx => congrArg (inner ℝ (m x)) hx))
  rw [hin m _ Filter.EventuallyEq.rfl] at hs
  change (∫ x, f x) = 0 at hs
  rw [integral_all_vacuum_components geo hi] at hs
  have hsum : (∑ S ∈ geo.finiteVacuum.toFinset, ∫ x in S, f x) = ∫ x in D, rotationSource m Q.grad x := by
    have hv {S : Set (E 3)} (hS : S ∈ vacuumComponents G) (x) (hx : x ∈ S) :
        f x = (if S = D then 1 else 0)*rotationSource m Q.grad x := by
      have he : (χ : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => if S = D then 1 else 0 := by
        filter_upwards [(vacuumComponent_open_disjoint hS).1.mem_nhds hx] with y hy using hχ S hS y hy
      have hz : gradient χ x = 0 := by ext i; simp [gradient,spatialPartial,he.fderiv_eq]
      by_cases h : S = D <;> simp [f,V,hz,hχ S hS x hx,h,rotationSource]
    rw [Finset.sum_eq_single_of_mem D (geo.finiteVacuum.mem_toFinset.mpr hD)]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem (vacuumComponent_open_disjoint hD).1.measurableSet] with x hx
      simpa using hv hD x hx
    · intro S hs hne
      have hS := geo.finiteVacuum.mem_toFinset.mp hs
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (vacuumComponent_open_disjoint hS).1.measurableSet] with x hx
      change f x = 0
      simpa only [ite_eq_right hne,zero_mul] using hv hS x hx
  change -(∫ x in G, f x) = _
  rw [hsum] at hs; linarith only [hs]

end Cowling.Weak
