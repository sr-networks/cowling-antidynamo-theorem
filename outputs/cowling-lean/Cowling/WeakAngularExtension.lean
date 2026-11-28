module
public import Cowling.WeakInteriorExtension
public import Cowling.WeakRotationExtension
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace Cowling.Weak

/-- Folding each circular orbit onto its meridian preserves height and contracts
Euclidean distances, including at points on the rotation axis. -/
theorem meridian_fold_lipschitz : LipschitzWith 1 (fun x : E 3 => meridianSection (squareCoordinates x)) := by
  apply LipschitzWith.mk_one
  intro x y
  let h (v : E 3) : E 3 := !₂[v 0,v 1,0]
  have hn (v : E 3) : Real.sqrt (rhoSquared3 v) = ‖h v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (h v)),norm3_sq]
    simp [h,rhoSquared3]
  have he := abs_norm_sub_norm_le (h x) (h y)
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr he
  rw [sq_abs,norm3_sq] at hs
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3_sq,norm3_sq]
  simpa [meridianSection,squareCoordinates,hn,h] using
    add_le_add_right hs ((x 2-y 2)^2)

theorem rotation_orbit_derivative (x : E 3) :
    HasDerivAt (fun θ => rotate θ x) (rotationGenerator x) 0 := by
  let e := cartesianBasis
  have hc := ((Real.hasDerivAt_cos 0).mul_const (x 0)).sub ((Real.hasDerivAt_sin 0).mul_const (x 1))
  have hs := ((Real.hasDerivAt_sin 0).mul_const (x 0)).add ((Real.hasDerivAt_cos 0).mul_const (x 1))
  have he (θ) : rotate θ x = (Real.cos θ*x 0-Real.sin θ*x 1) • e 0+
      (Real.sin θ*x 0+Real.cos θ*x 1) • e 1+x 2 • e 2 := by
    ext i; fin_cases i <;> simp [rotate,e,cartesianBasis,EuclideanSpace.single]
  have hv : rotationGenerator x = (-(x 1)) • e 0+(x 0) • e 1 := by
    ext i; fin_cases i <;> simp [rotationGenerator,e,cartesianBasis,EuclideanSpace.single]
  simp only [he,hv]
  simpa using (((hc.smul_const (e 0)).add (hs.smul_const (e 1))).add_const (x 2 • e 2))

/-- Rademacher's derivative of a bounded Lipschitz axisymmetric scalar is its
global distributional gradient and annihilates the azimuthal direction. -/
theorem lipschitz_axis_test_weight {F : E 3 → ℝ} {K : ℝ≥0} {L : ℝ} (hf : LipschitzWith K F)
    (hb : ∀ x, |F x| ≤ L) (hr : ∀ θ x, F (rotate θ x) = F x) :
    ∃ Q : ToroidalTestWeight univ, Q.value = F ∧ Q.bound = max L (K : ℝ) := by
  let g := fun x => (InnerProductSpace.toDual ℝ (E 3)).symm (fderiv ℝ F x)
  have hg : Measurable g := (InnerProductSpace.toDual ℝ (E 3)).symm.continuous.measurable.comp (measurable_fderiv ℝ F)
  have hn (x) : ‖g x‖ ≤ K := by
    simpa only [g,LinearIsometryEquiv.norm_map] using (norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x))
  have hpair (x v) : inner ℝ (g x) v = fderiv ℝ F x v := InnerProductSpace.toDual_symm_apply
  have hd := hf.ae_differentiableAt (μ := (volume : Measure (E 3)))
  refine ⟨⟨F,g,max L (K:ℝ),hf.continuous.measurable,hg,
    fun x => (hb x).trans (le_max_left ..),fun x => (hn x).trans (le_max_right ..),?_,?_,by simp⟩,rfl,rfl⟩
  · intro X
    let e := cartesianBasis
    let φ (i : Fin 3) := coordTest X i
    have hi (i : Fin 3) : (∫ x, F x*spatialPartial i (φ i) x) =
        -(∫ x, (φ i x)*fderiv ℝ F x (e i)) := by
      obtain ⟨C,hC⟩ := (φ i).contDiff.lipschitzWith_of_hasCompactSupport (φ i).hasCompactSupport (by simp)
      have h := hf.integral_lineDeriv_mul_eq (μ := volume) hC (φ i).hasCompactSupport (e i)
      have hx (x) := ((φ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv (v := -(e i))
      simp only [hx,map_neg,neg_mul,integral_neg] at h
      have hr' : (∫ x, lineDeriv ℝ F x (e i)*φ i x) = ∫ x, φ i x*fderiv ℝ F x (e i) :=
        integral_congr_ae (hd.mono (fun x hh => by dsimp only; rw [hh.lineDeriv_eq_fderiv,mul_comm]))
      rw [hr'] at h
      have hcomm (x) : F x*spatialPartial i (φ i) x = fderiv ℝ (φ i : E 3 → ℝ) x (e i)*F x := mul_comm ..
      simp only [hcomm]; linarith only [h]
    have hl (i : Fin 3) : Integrable (fun x => F x*spatialPartial i (φ i) x) :=
      ((partialTest i (φ i)).contDiff.continuous.integrable_of_hasCompactSupport
        (partialTest i (φ i)).hasCompactSupport).bdd_mul hf.continuous.aestronglyMeasurable (ae_of_all _ hb)
    have hri (i : Fin 3) : Integrable (fun x => φ i x*fderiv ℝ F x (e i)) := by
      have hiφ : Integrable (φ i : E 3 → ℝ) volume := (φ i).contDiff.continuous.integrable_of_hasCompactSupport (φ i).hasCompactSupport
      apply hiφ.mul_bdd (measurable_fderiv_apply_const ℝ F (e i)).aestronglyMeasurable (c := (K:ℝ))
      filter_upwards with x
      have h := (fderiv ℝ F x).le_opNorm (e i)
      simpa [e,cartesianBasis] using h.trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg (e i)))
    simp only [divergence,Finset.mul_sum,hpair]
    change (∫ x, ∑ i, F x*spatialPartial i (φ i) x) = -(∫ x, fderiv ℝ F x (X x))
    simp_rw [cartesian_linear_apply (fderiv ℝ F _) (X _)]
    change (∫ x, ∑ i, F x*spatialPartial i (φ i) x) = -(∫ x, ∑ i, φ i x*fderiv ℝ F x (e i))
    rw [integral_finsetSum _ (fun i _ => hl i),integral_finsetSum _ (fun i _ => hri i)]
    simp only [hi,Finset.sum_neg_distrib]
  · filter_upwards [hd] with x hx
    have hzero : rotate 0 x = x := by ext i; fin_cases i <;> simp [rotate]
    have hx' : DifferentiableAt ℝ F (rotate 0 x) := by rwa [hzero]
    have hc := hx'.hasFDerivAt.comp_hasDerivAt 0 (rotation_orbit_derivative x)
    change HasDerivAt (fun θ => F (rotate θ x)) _ 0 at hc
    simp only [hr,hzero] at hc
    have he := hc.unique (hasDerivAt_const 0 (F x))
    have hu : unitCavityField x = (rhoSquared3 x)⁻¹ • rotationGenerator x := by
      ext i; fin_cases i <;> simp [unitCavityField,rotationGenerator,div_eq_mul_inv,mul_comm]
    rw [hpair,hu,map_smul,he,smul_zero]

/-- A continuous representative of an axisymmetric scalar in the open conductor
agrees almost everywhere there with its restriction to the meridian. -/
theorem meridian_fold_represents {G : Set (E 3)} (geo : Geometry G) {f u : E 3 → ℝ}
    (hf : Continuous f) (he : f =ᵐ[volume.restrict G] u)
    (hrot : ∀ θ, ∀ᵐ x ∂volume.restrict G, u (rotate θ x) = u x) :
    (fun x => f (meridianSection (squareCoordinates x))) =ᵐ[volume.restrict G] u := by
  have hr (θ) : EqOn (fun x => f (rotate θ x)) f G := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ geo.isOpen
      ((hf.comp (axialRotation θ).continuous).continuousOn) hf.continuousOn
    have hθ := (axialRotation_preserves_volume θ).quasiMeasurePreserving.ae
      ((ae_restrict_iff' geo.isOpen.measurableSet).mp he)
    filter_upwards [ae_restrict_of_ae (s := G) hθ,ae_restrict_mem geo.isOpen.measurableSet,
      he,hrot θ] with x hx hxG he' hr'
    exact (hx ((geo.rotational θ x).mpr hxG)).trans (hr'.trans he'.symm)
  filter_upwards [he,ae_restrict_mem geo.isOpen.measurableSet] with x hx hG
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  change f (meridianSection (rhoSquared3 x,x 2)) = _
  rw [hθ]
  exact (hr θ hG).trans hx

/-- Every admissible angular velocity has the bounded axisymmetric weak
extension required by nonlinear Faraday testing on almost every time slice.
The bound is uniform over the whole coefficient class on the geometry. -/
theorem admissible_angular_extension {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a M L : ℝ} {c : Coefficients}, 0 ≤ L → Admissible G c a M L →
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ Q : ToroidalTestWeight univ,
        Q.bound ≤ C*L ∧ ∀ᵐ x ∂volume.restrict G, c.omega (t,x) = Q.value x := by
  obtain ⟨C,hC⟩ := geometry_bounded_lipschitz_extension geo
  refine ⟨max 1 (C:ℝ),le_max_of_le_left zero_le_one,?_⟩
  intro a M L c hL hc
  filter_upwards [admissible_rotation_slices hc,hc.2.2.2.1.2] with t ht hrot
  obtain ⟨g,hg⟩ := ht
  obtain ⟨f,hf,hb,he⟩ := hC hL hg
  let F := fun x => f (meridianSection (squareCoordinates x))
  have hF : LipschitzWith (C*Real.toNNReal L) F := by simpa only [F,Function.comp_def,mul_one] using hf.comp meridian_fold_lipschitz
  have hrotF (θ x) : F (rotate θ x) = F x := by
    have hρ : rhoSquared3 (rotate θ x) = rhoSquared3 x := by
      simpa [rhoSquared3,horizontalMoment,pow_two] using (rotate_moments θ x x).1
    change f (meridianSection (rhoSquared3 (rotate θ x),x 2)) = _
    rw [hρ]; rfl
  obtain ⟨Q,hval,hbound⟩ := lipschitz_axis_test_weight hF (fun x => hb _) hrotF
  refine ⟨Q,?_,?_⟩
  · rw [hbound,NNReal.coe_mul,Real.coe_toNNReal _ hL,max_le_iff]
    exact ⟨by simpa using (mul_le_mul_of_nonneg_right (le_max_left 1 (C:ℝ)) hL),
      mul_le_mul_of_nonneg_right (le_max_right 1 (C:ℝ)) hL⟩
  · rw [hval]
    exact (meridian_fold_represents geo hf.continuous he hrot).symm

/-- The nonlinear rotational power splits on every allowed geometry under the
original interior coefficient bounds, with one uniformly bounded extension
per time slice and all vacuum components in the sum. -/
theorem solution_interior_rotation_split {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ Q : ToroidalTestWeight univ,
      (∀ᵐ x ∂volume.restrict G, c.omega (t,x) = Q.value x) ∧
      ∀ (W : ToroidalTestWeight G) (R : Set (E 3) → ℝ),
      (∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D) →
      ∀ {ε : ℝ} (he : 0 < ε),
        let m := meridionalProjection (B t)
        (∫ x in G, inner ℝ (weightedToroidalCurrent W he (B t) (J t) x)
          (c.omega (t,x) • cross3 (rotationGenerator x) (B t x))) =
          (∫ x in G, (W.value x*massSlope ε (toroidalAmplitude x (B t x)))*rotationSource m Q.grad x)+
            ∑ D ∈ geo.finiteVacuum.toFinset, cavityTestCoefficient ε R (B t) D*(∫ x in D, rotationSource m Q.grad x) := by
  obtain ⟨_,_,h⟩ := admissible_angular_extension geo
  filter_upwards [h hL hc,solution_weak_extension_rotation_split geo ha hab hL hc sol hs] with t ht hsplit
  obtain ⟨Q,_,he⟩ := ht
  exact ⟨Q,he,hsplit Q he⟩

/-- The rotational power in the nonlinear Faraday equation is bounded uniformly
over all times of testing, all regularization scales, and all admissible
coefficients with the prescribed interior bound. Every matching cavity value
is included in the estimate. -/
theorem solution_nonlinear_rotational_power_bound {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a M L : ℝ}, 0 < a → a ≤ M → 0 ≤ L → ∀ {c : Coefficients},
      Admissible G c a M L → ∀ {B J}, Solution G c B J → Axisymmetric (B 0) →
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (W : ToroidalTestWeight G) (R : Set (E 3) → ℝ),
        (∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D) →
        ∀ {ε : ℝ} (he : 0 < ε),
          |∫ x in G, inner ℝ (weightedToroidalCurrent W he (B t) (J t) x)
            (c.omega (t,x) • cross3 (rotationGenerator x) (B t x))| ≤
            W.bound*(C*L*‖meridionalProjection (B t)‖) := by
  classical
  obtain ⟨K,hK,hext⟩ := admissible_angular_extension geo
  let U := G ∪ ⋃ D ∈ toroidalCavities geo, D
  have hcomp {D} (h : D ∈ toroidalCavities geo) := (mem_toroidalCavities geo).mp h
  have hbU : Bornology.IsBounded U := geo.bounded.union ((Bornology.isBounded_biUnion_finset _).mpr
    (fun D h => (hcomp h).2.1))
  have hoU : IsOpen U := geo.isOpen.union (isOpen_biUnion (fun D h => (vacuumComponent_open_disjoint (hcomp h).1).1))
  obtain ⟨V,hV,hvol⟩ := bounded_region_norm_integral hoU.measurableSet hbU
  let S := geo.finiteVacuum.toFinset
  refine ⟨(1+(S.card : ℝ))*K*V,by positivity,?_⟩
  intro a M L ha hab hL c hc B J sol hrot
  filter_upwards [hext hL hc,solution_weak_extension_rotation_split geo ha hab hL hc sol hrot] with t ht hsplit
  obtain ⟨Q,hQ,hmatch⟩ := ht
  intro W R hR ε he
  let m := meridionalProjection (B t)
  have hW : 0 ≤ W.bound := (abs_nonneg _).trans (W.value_bound 0)
  have slope (v z : ℝ) (hv : |v| ≤ W.bound) : |v*massSlope ε z| ≤ W.bound := by
    rw [abs_mul]
    exact (mul_le_mul hv (massSlope_bounds he z).1 (abs_nonneg _) hW).trans_eq (mul_one _)
  let F := rotationSource m Q.grad
  let P := W.bound*(K*L*(V*‖m‖))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have bound {D : Set (E 3)} (hd : D ⊆ U) :
      IntegrableOn F D ∧ (∫ x in D, |F x|) ≤ K*L*(V*‖m‖) := by
    obtain ⟨hi,hv⟩ := hvol m
    have hsubset := setIntegral_mono_set hi (ae_of_all _ (fun x => norm_nonneg (m x))) (ae_of_all _ hd)
    obtain ⟨hf,hf'⟩ := rotation_integral_estimate m Q.grad_measurable.aestronglyMeasurable
      (ae_of_all _ (fun x => (Q.grad_bound x).trans hQ)) (hi.mono_set hd)
    exact ⟨hf,hf'.trans (mul_le_mul_of_nonneg_left (hsubset.trans hv) (mul_nonneg hK hL))⟩
  let ψ := fun x => W.value x*massSlope ε (toroidalAmplitude x (B t x))
  have hm : Measurable ψ := W.value_measurable.mul ((continuous_iff_continuousAt.mpr (fun a =>
    (massDensity_hasDerivAt he a).2.continuousAt)).measurable.comp (toroidalAmplitude_measurable (B t)))
  have bulk : |∫ x in G, ψ x*F x| ≤ P := by
    obtain ⟨hf,hbound⟩ := bound (D := G) subset_union_left
    have hψ := ae_of_all (volume.restrict G) (fun x => slope _ (toroidalAmplitude x (B t x)) (W.value_bound x))
    apply abs_integral_le_integral_abs.trans
    calc
      (∫ x in G, |ψ x*F x|) ≤ ∫ x in G, W.bound*|F x| := by
        apply integral_mono_ae (hf.bdd_mul hm.aestronglyMeasurable hψ).abs (hf.abs.const_mul _) _
        filter_upwards [hψ] with x hx
        exact (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      _ ≤ P := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hbound hW
  let node := fun D => cavityTestCoefficient ε R (B t) D * (∫ x in D, F x)
  have hnode (D) (hD : D ∈ S) : |node D| ≤ P := by
    have hd : D ∈ vacuumComponents G := geo.finiteVacuum.mem_toFinset.mp hD
    by_cases ht : isToroidalCavity D
    · have hDU : D ⊆ U := fun x hx => Or.inr (mem_iUnion₂.mpr ⟨D,(mem_toroidalCavities geo).mpr ⟨hd,ht⟩,hx⟩)
      obtain ⟨_,hbound⟩ := bound hDU
      obtain ⟨y,hy,hc⟩ := hd
      have hn : D.Nonempty := ⟨y,hc.symm ▸ mem_connectedComponentIn hy⟩
      have ho := (vacuumComponent_open_disjoint (geo.finiteVacuum.mem_toFinset.mp hD)).1
      let : NeZero (volume.restrict D) := ⟨fun hz => (ho.measure_pos volume hn).ne' (Measure.restrict_eq_zero.mp hz)⟩
      obtain ⟨x,hx⟩ := (hR D (geo.finiteVacuum.mem_toFinset.mp hD) ht).exists
      simp only [node,cavityTestCoefficient,ite_eq_left ht,abs_mul (R D*_) _]
      exact mul_le_mul (slope _ _ (hx ▸ W.value_bound x)) (abs_integral_le_integral_abs.trans hbound) (abs_nonneg _) hW
    · simpa [node,cavityTestCoefficient,ht] using hP
  have hsum : |∑ D ∈ S, node D| ≤ (S.card : ℝ)*P := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hnode).trans_eq (by simp [nsmul_eq_mul]))
  rw [hsplit Q hmatch W R hR he]
  exact (abs_add_le ..).trans ((add_le_add bulk hsum).trans_eq (by dsimp [P,m]; ring))

end Cowling.Weak
