module
public import Cowling.WeakSignedRotation
public import Cowling.WeakWallDiffusion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

theorem generator_cross_curl {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (hd : ∀ x, divergence f x = 0)
    (x : E 3) : curl3 (fun y => cross3 (rotationGenerator y) (f y)) x = 0 := by
  let F := fun (i : Fin 3) (y : E 3) => f y i
  let c := fun (k : Fin 3) (i : Fin 3) (y : E 3) => y k*F i y
  have hder (k i a : Fin 3) : spatialPartial a (c k i) x =
      x k*spatialPartial a (F i) x+F i x*(if k=a then 1 else 0) := by
    have h := (EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).hasFDerivAt.fun_mul
      (((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiable.comp hf) x).hasFDerivAt
    change fderiv ℝ (fun y : E 3 => y k*f y i) x _ = _
    have h' := h.fderiv
    change fderiv ℝ (fun y : E 3 => y k*f y i) x = _ at h'
    rw [h']; simp [spatialPartial,F,EuclideanSpace.single,Function.comp_def]
  have hc k i : Differentiable ℝ (c k i) := (EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).differentiable.mul
    ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiable.comp hf)
  let v := fun y => cross3 (rotationGenerator y) (f y)
  have h0 : (fun y => v y 0) = c 0 2 := by funext y; simp [v,c,F,cross3,rotationGenerator]
  have h1 : (fun y => v y 1) = c 1 2 := by funext y; simp [v,c,F,cross3,rotationGenerator]
  have h2 : (fun y => v y 2) = -(c 0 0+c 1 1) := by funext y; simp [v,c,F,cross3,rotationGenerator]; ring
  have hd2 i : spatialPartial i (-(c 0 0+c 1 1)) x = -(spatialPartial i (c 0 0) x+spatialPartial i (c 1 1) x) := by
    simp only [spatialPartial,fderiv_neg,fderiv_add (hc 0 0 x) (hc 1 1 x),neg_apply,add_apply]
  have hr i := infinitesimal_rotation hf ha x i
  have h₀ := hr 0; have h₁ := hr 1; have h₂ := hr 2
  change -x 1*spatialPartial 0 (F 0) x+x 0*spatialPartial 1 (F 0) x = -F 1 x at h₀
  change -x 1*spatialPartial 0 (F 1) x+x 0*spatialPartial 1 (F 1) x = F 0 x at h₁
  change -x 1*spatialPartial 0 (F 2) x+x 0*spatialPartial 1 (F 2) x = 0 at h₂
  have hdiv := hd x
  change (∑ i, spatialPartial i (F i) x) = 0 at hdiv
  rw [Fin.sum_univ_three] at hdiv
  change curl3 v x = 0
  unfold curl3; rw [h0,h1,h2]
  simp only [hd2,hder]
  ext i; fin_cases i <;> simp <;> nlinarith only [h₀,h₁,h₂,congrArg (x 0*·) hdiv,congrArg (x 1*·) hdiv]

theorem curl_scalar_mul {f : E 3 → E 3} (hf : Differentiable ℝ f) (θ : Test ℝ) (x : E 3) :
    curl3 (fun y => θ y • f y) x = cross3 (gradient θ x) (f x)+θ x • curl3 f x := by
  have h (i k : Fin 3) : spatialPartial i (fun y => (θ y • f y) k) x =
      θ x*spatialPartial i (fun y => f y k) x+f x k*spatialPartial i θ x :=
    partial_mul (θ.contDiff.differentiable (by simp) x) (((EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).differentiable.comp hf) x) i
  change ∀ i k : Fin 3, spatialPartial i (fun y => θ y*f y k) x = _ at h
  ext i; fin_cases i <;> simp [curl3,cross3,h,gradient] <;> ring

theorem rotation_curl_probe {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (hd : ∀ x, divergence f x = 0)
    (θ : Test ℝ) (hθ : ∀ x, inner ℝ (rotationGenerator x) (gradient θ x) = 0) :
    ∃ X : Test (E 3), (∀ x, X x = θ x • cross3 (rotationGenerator x) (f x)) ∧
      ∀ x, curl3 X x = inner ℝ (f x) (gradient θ x) • rotationGenerator x := by
  let v := fun y => cross3 (rotationGenerator y) (f y)
  have hv : ContDiff ℝ ∞ v := by
    apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> dsimp [v,cross3,rotationGenerator] <;> fun_prop
  let X : Test (E 3) := ⟨fun y => θ y • v y,θ.contDiff.smul hv,θ.hasCompactSupport.smul_right,subset_univ _⟩
  refine ⟨X,fun _ => rfl,fun x => ?_⟩
  change curl3 (fun y => θ y • v y) x = _
  rw [curl_scalar_mul (hv.differentiable (by simp)),generator_cross_curl (hf.differentiable (by simp)) ha hd,smul_zero,add_zero]
  have hz := hθ x; rw [inner_eq_dot,dot,Fin.sum_univ_three] at hz
  ext i
  fin_cases i <;> simp [v,cross3,inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator] at hz ⊢ <;>
    nlinarith only [congrArg ((f x 0)*·) hz,congrArg ((f x 1)*·) hz,congrArg ((f x 2)*·) hz]

/-- A bounded vector coefficient times an L² field gives an L² field after a
cross product, and bounded scalar coefficients can be tested in the same way. -/
theorem rotation_dual_fields (θ : Test ℝ) (F K : Field) :
    MemLp (fun x => cross3 (K x) (θ x • rotationGenerator x)) 2 volume ∧
    MemLp (fun x => toroidalAmplitude x (F x) • gradient θ x) 2 volume := by
  have hr : Continuous rotationGenerator := by unfold rotationGenerator; fun_prop
  have hv := θ.contDiff.continuous.smul hr
  obtain ⟨C,_,hb⟩ := (θ.hasCompactSupport.smul_right.isCompact_range hv).isBounded.exists_pos_norm_le
  have hm := (Lp.stronglyMeasurable K).measurable
  constructor
  · apply ((Lp.memLp K).norm.const_mul C).mono'
    · apply Measurable.aestronglyMeasurable
      apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
      apply measurable_pi_iff.mpr; intro i; fin_cases i <;> dsimp [cross3,rotationGenerator] <;> fun_prop
    · filter_upwards with x
      apply (norm_cross3_le ..).trans; rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _ (mem_range_self x)) (norm_nonneg _)
  · let g := gradTest θ
    have h := hr.norm.mul g.contDiff.continuous.norm
    obtain ⟨Q,_,hq⟩ := (g.hasCompactSupport.norm.mul_left.isCompact_range h).isBounded.exists_pos_norm_le
    apply ((Lp.memLp F).norm.const_mul Q).mono' ((toroidalAmplitude_measurable F).aestronglyMeasurable.smul g.contDiff.continuous.aestronglyMeasurable)
    filter_upwards with x
    have hA : toroidalAmplitude x (F x) = inner ℝ (rotationGenerator x) (F x) := by
      simp [inner_eq_dot,dot,Fin.sum_univ_three,toroidalAmplitude,rotationGenerator]; ring
    have hb : ‖rotationGenerator x‖*‖gradient θ x‖ ≤ Q := (le_abs_self _).trans (hq _ (mem_range_self x))
    change ‖toroidalAmplitude x (F x) • gradient θ x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,hA]
    calc
      _ ≤ (‖rotationGenerator x‖*‖F x‖)*‖gradient θ x‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ..) (norm_nonneg _)
      _ = (‖rotationGenerator x‖*‖gradient θ x‖)*‖F x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem rotation_dual_pair (x k m : E 3) (a : ℝ) :
    inner ℝ m (cross3 k (a • rotationGenerator x)) = inner ℝ k (a • cross3 (rotationGenerator x) m) := by
  simp [inner_eq_dot,dot,Fin.sum_univ_three,cross3,rotationGenerator]; ring

/-- The physical rotation term from any global Faraday test has an exact bulk
representation for smooth axisymmetric angular velocity. The test field and its
curl only require the original graph regularity. -/
theorem rotation_graph_identity {F K m : Field}
    (hcurlF : ∀ X : Test (E 3), (∫ x, inner ℝ (F x) (curl3 X x)) = ∫ x, inner ℝ (K x) (X x))
    (ha : Axisymmetric m) (hd : Solenoidal m) (θ : Test ℝ)
    (hθ : ∀ x, inner ℝ (rotationGenerator x) (gradient θ x) = 0) :
    (∫ x, inner ℝ (K x) (θ x • cross3 (rotationGenerator x) (m x))) =
      ∫ x, toroidalAmplitude x (F x)*inner ℝ (m x) (gradient θ x) := by
  obtain ⟨hk,hf⟩ := rotation_dual_fields θ F K
  let u := hk.toLp _
  let v := hf.toLp _
  have h1 (n : Field) {f : E 3 → E 3} (he : n =ᵐ[volume] f) :
      inner ℝ n u = ∫ x, inner ℝ (K x) (θ x • cross3 (rotationGenerator x) (f x)) := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp,he] with x hx hy; change u x = _ at hx; rw [hx,hy,rotation_dual_pair]
  have h2 (n : Field) {f : E 3 → E 3} (he : n =ᵐ[volume] f) :
      inner ℝ n v = ∫ x, toroidalAmplitude x (F x)*inner ℝ (f x) (gradient θ x) := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,he] with x hx hy; change v x = _ at hx; rw [hx,hy,real_inner_smul_right]
  rw [←h1 m (Filter.EventuallyEq.rfl),←h2 m (Filter.EventuallyEq.rfl)]
  let S := {n : Field | inner ℝ n u = inner ℝ n v}
  have hc : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  change m ∈ S
  apply hc.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨f,hn,hs,hr,hdiv,hclose⟩ := smooth_solenoidal_approximation m ha hd he
  obtain ⟨X,hX,hcurl⟩ := rotation_curl_probe hs hr hdiv θ hθ
  refine ⟨hn.toLp f,?_,by rwa [dist_comm,dist_eq_norm]⟩
  change inner ℝ (hn.toLp f) u = inner ℝ (hn.toLp f) v
  rw [h1 _ hn.coeFn_toLp,h2 _ hn.coeFn_toLp]
  have hA (x) : inner ℝ (F x) (rotationGenerator x) = toroidalAmplitude x (F x) := by
    simp [inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator,toroidalAmplitude]; ring
  simpa only [hX,hcurl,real_inner_smul_right,hA,mul_comm (inner ℝ (f _) _)] using (hcurlF X).symm

theorem circulation_of_mode {x : E 3} (hρ : rhoSquared3 x ≠ 0) (a : ℝ) :
    toroidalAmplitude x (a • unitCavityField x) = a := by
  simp [toroidalAmplitude,unitCavityField,div_eq_mul_inv]
  field_simp [hρ]; unfold rhoSquared3; ring

/-- The angular velocity gradient in each vacuum component represents the signed
flux of the rotational electromotive term for any smooth global extension.
The physical current on the left vanishes in the vacuum. -/
theorem rotation_graph_cavity_split {G : Set (E 3)} (geo : Geometry G) {F K m : Field}
    (hg : CurlGraph G F K) (ha : Axisymmetric m) (hd : Solenoidal m) (θ : Test ℝ)
    (hθ : ∀ x, inner ℝ (rotationGenerator x) (gradient θ x) = 0)
    (k : Set (E 3) → ℝ) (hv : ∀ D ∈ vacuumComponents G, CarriesMode D F (k D)) :
    (∫ x in G, inner ℝ (K x) (θ x • cross3 (rotationGenerator x) (m x))) =
      (∫ x in G, toroidalAmplitude x (F x)*rotationSource m (gradient θ) x)+
        ∑ D ∈ geo.finiteVacuum.toFinset, k D*(∫ x in D, rotationSource m (gradient θ) x) := by
  have h := rotation_graph_identity hg.curl_eq ha hd θ hθ
  obtain ⟨_,hf⟩ := rotation_dual_fields θ F K
  have hi : Integrable (fun x => toroidalAmplitude x (F x)*rotationSource m (gradient θ) x) := by
    apply (L2.integrable_inner (𝕜 := ℝ) m (hf.toLp _)).congr
    filter_upwards [hf.coeFn_toLp] with x hx; rw [hx,real_inner_smul_right]; rfl
  have hG : (∫ x in G, inner ℝ (K x) (θ x • cross3 (rotationGenerator x) (m x))) =
      ∫ x, inner ℝ (K x) (θ x • cross3 (rotationGenerator x) (m x)) := by
    rw [←integral_indicator geo.isOpen.measurableSet]; apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hg.vacuum] with x hx
    by_cases he : x ∈ G <;> simp [he,hx]
  rw [hG,h,show (fun x => toroidalAmplitude x (F x)*inner ℝ (m x) (gradient θ x)) =
    (fun x => toroidalAmplitude x (F x)*rotationSource m (gradient θ) x) from rfl,integral_all_vacuum_components geo hi]
  congr 1; apply Finset.sum_congr rfl
  intro D hD
  rw [←integral_const_mul]; apply integral_congr_ae
  filter_upwards [hv D (geo.finiteVacuum.mem_toFinset.mp hD),ae_restrict_of_ae (s := D)
    (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hx hy
  have hr : 0 < Real.sqrt (rhoSquared3 x) := hy
  rw [hx,circulation_of_mode (Real.sqrt_pos.mp hr).ne']

theorem axisymmetric_meridional_projection {b : Field} (hb : Axisymmetric b) : Axisymmetric (meridionalProjection b) := by
  intro s
  filter_upwards [meridionalProjection_ae b,(axialRotation_preserves_volume s).quasiMeasurePreserving.ae
    (meridionalProjection_ae b),hb s] with x hx hy hr
  rw [hy,hx,hr,meridionalPart_rotate]

theorem generator_cross_meridional (x b : E 3) :
    cross3 (rotationGenerator x) b = cross3 (rotationGenerator x) (b-azimuthalPart x b) := by
  ext i; fin_cases i <;> simp [cross3,azimuthalPart,unitCavityField,rotationGenerator,div_eq_mul_inv]; ring

/-- For the weighted regularized sign test the rotation pairing splits into the
conductor source and one signed flux per cavity. On each good time slice the
formula applies simultaneously to all smooth axisymmetric angular velocities. -/
theorem solution_nonlinear_rotation_split {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (θ : Test ℝ),
      (∀ x, inner ℝ (rotationGenerator x) (gradient θ x) = 0) →
      (∀ᵐ x ∂volume.restrict G, c.omega (t,x) = θ x) →
      ∀ (W : ToroidalTestWeight G) (R : Set (E 3) → ℝ),
      (∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D) →
      ∀ {ε : ℝ} (he : 0 < ε),
        let m := meridionalProjection (B t)
        (∫ x in G, inner ℝ (weightedToroidalCurrent W he (B t) (J t) x)
          (c.omega (t,x) • cross3 (rotationGenerator x) (B t x))) =
          (∫ x in G, (W.value x*massSlope ε (toroidalAmplitude x (B t x)))*rotationSource m (gradient θ) x)+
            ∑ D ∈ geo.finiteVacuum.toFinset, cavityTestCoefficient ε R (B t) D*(∫ x in D, rotationSource m (gradient θ) x) := by
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with t hg ht
  have hrot := solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht
  let m := meridionalProjection (B t)
  have hm : Axisymmetric m := axisymmetric_meridional_projection hrot
  have hd := (axisymmetric_component_graphs hg hrot).2.solenoidal
  intro θ hθ hΩ W R hR ε he
  have h := rotation_graph_cavity_split geo (weighted_nonlinear_toroidal_graph W he hg hrot) hm hd θ hθ
    _ (fun D hD => solution_all_vacuum_test_values geo W he R hR sol ht hrot hD)
  have hleft : ∀ᵐ x ∂volume.restrict G, c.omega (t,x) • cross3 (rotationGenerator x) (B t x) =
      θ x • cross3 (rotationGenerator x) (m x) := by
    filter_upwards [hΩ,ae_restrict_of_ae (s := G) (meridionalProjection_ae (B t))] with x ho hx
    rw [ho]; congr 1
    change m x = _ at hx
    rw [hx]; exact generator_cross_meridional ..
  have hbulk : ∀ᵐ x ∂volume.restrict G, toroidalAmplitude x (weightedToroidalTest W he (B t) x) =
      W.value x*massSlope ε (toroidalAmplitude x (B t x)) := by
    filter_upwards [ae_restrict_of_ae (s := G) (weightedToroidalTest_ae W he (B t)),ae_restrict_of_ae (s := G)
      (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hx hy
    have hr : 0 < Real.sqrt (rhoSquared3 x) := hy
    rw [hx,circulation_of_mode (Real.sqrt_pos.mp hr).ne']
  exact (integral_congr_ae (hleft.mono (fun x hx => congrArg (inner ℝ _) hx))).trans
    (h.trans (congrArg (·+_) (integral_congr_ae (hbulk.mono (fun x hx => congrArg (·*_) hx)))))

/-- The vacuum representation of a signed rotation flux equals its conductor
definition. Consequently the value is independent of the smooth extension of
angular velocity into that cavity. -/
theorem rotationNode_smooth_extension {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    {m : Field} (hd : Solenoidal m) (θ χ : Test ℝ)
    (hχ : ∀ S ∈ vacuumComponents G, ∀ x ∈ S, χ x = if S = D then 1 else 0) :
    rotationNode G θ (gradient θ) m χ = ∫ x in D, rotationSource m (gradient θ) x := by
  classical
  let φ : Test ℝ := ⟨fun x => θ x*χ x,θ.contDiff.mul χ.contDiff,θ.hasCompactSupport.mul_right,subset_univ _⟩
  have hp (x) : gradient φ x = θ x • gradient χ x+χ x • gradient θ x := by
    ext i; exact partial_mul (θ.contDiff.differentiable (by simp) x) (χ.contDiff.differentiable (by simp) x) i
  let f := fun x => inner ℝ (m x) (gradient φ x)
  have hi : Integrable f := physical_test_pair_integrable m (gradTest φ)
  have h : (∫ x in G, f x)+∑ S ∈ geo.finiteVacuum.toFinset, ∫ x in S, f x = 0 :=
    (integral_all_vacuum_components geo hi).symm.trans (hd φ)
  have ht {S : Set (E 3)} (hS : S ∈ vacuumComponents G) (x) (hx : x ∈ S) :
      f x = (if S = D then 1 else 0)*rotationSource m (gradient θ) x := by
    have he : (χ : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => if S = D then 1 else 0 := by
      filter_upwards [(vacuumComponent_open_disjoint hS).1.mem_nhds hx] with y hy using hχ S hS y hy
    have hzero : gradient χ x = 0 := by ext i; simp [gradient,spatialPartial,he.fderiv_eq]
    dsimp only [f]; rw [hp,hzero,smul_zero,zero_add,hχ S hS x hx,real_inner_smul_right]; rfl
  have hsingle : (∑ S ∈ geo.finiteVacuum.toFinset, ∫ x in S, f x) = ∫ x in D, rotationSource m (gradient θ) x := by
    rw [Finset.sum_eq_single_of_mem D (geo.finiteVacuum.mem_toFinset.mpr hD)]
    · exact integral_congr_ae ((ae_restrict_mem (vacuumComponent_open_disjoint hD).1.measurableSet).mono
        (fun x hx => by simpa using ht hD x hx))
    · intro S hs hne
      have hS := geo.finiteVacuum.mem_toFinset.mp hs
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (vacuumComponent_open_disjoint hS).1.measurableSet] with x hx
      change f x = 0
      simpa only [ite_eq_right hne,zero_mul] using ht hS x hx
  rw [hsingle] at h
  change -(∫ x in G, inner ℝ (m x) (θ x • gradient χ x+χ x • gradient θ x)) = _
  simp only [←hp]; linarith only [h]

end Cowling.Weak
