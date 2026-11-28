module
public import Cowling.WeakAdjointBarrier
public import Cowling.WeakProjectedGraph

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- Multiplication by the rotation generator on a bounded measurable set is a bounded
map from scalar physical energy to vector physical energy. -/
def boundedAzimuthalLift {G : Set (E 3)} (hG : MeasurableSet G) (hb : Bornology.IsBounded G) : ScalarField →L[ℝ] Field := by
  let V := fun w : ScalarField => (bounded_generator_memLp hG hb w).toLp _
  let A : ScalarField →ₗ[ℝ] Field := {
    toFun := V
    map_add' := by
      intro u v; apply Lp.ext
      filter_upwards [(bounded_generator_memLp hG hb (u+v)).coeFn_toLp,(bounded_generator_memLp hG hb u).coeFn_toLp,
        (bounded_generator_memLp hG hb v).coeFn_toLp,Lp.coeFn_add u v,Lp.coeFn_add (V u) (V v)] with x h hu hv hs hsum
      change V (u+v) x = _ at h; change V u x = _ at hu; change V v x = _ at hv
      rw [h,hsum]; change _ = V u x+V v x
      rw [hu,hv]; by_cases hx : x ∈ G
      · simp only [indicator_of_mem hx,hs,Pi.add_apply,add_smul]
      · simp only [indicator_of_notMem hx,add_zero]
    map_smul' := by
      intro a v; apply Lp.ext
      filter_upwards [(bounded_generator_memLp hG hb (a • v)).coeFn_toLp,(bounded_generator_memLp hG hb v).coeFn_toLp,
        Lp.coeFn_smul a v,Lp.coeFn_smul a (V v)] with x h hv hs hprod
      change V (a • v) x = _ at h; change V v x = _ at hv
      change V (a • v) x = (a • V v) x
      rw [h,hprod]; change _ = a • V v x; rw [hv]
      by_cases hx : x ∈ G
      · simp only [indicator_of_mem hx,hs,Pi.smul_apply,smul_eq_mul,smul_smul]
      · simp only [indicator_of_notMem hx,smul_zero] }
  let R := Classical.choose hb.exists_pos_norm_le
  have hR : 0 < R := (Classical.choose_spec hb.exists_pos_norm_le).1
  have hr := (Classical.choose_spec hb.exists_pos_norm_le).2
  apply A.mkContinuous R
  intro w
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(bounded_generator_memLp hG hb w).coeFn_toLp] with x hx
  change V w x = _ at hx
  change ‖V w x‖ ≤ _
  rw [hx]
  by_cases hG : x ∈ G
  · rw [indicator_of_mem hG,norm_smul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans _ (hr x hG)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [rotationGenerator_norm_sq,norm3_sq]; unfold rhoSquared3; linarith only [sq_nonneg (x 2)]
  · rw [indicator_of_notMem hG,norm_zero]; positivity

theorem boundedAzimuthalLift_ae {G : Set (E 3)} (hG : MeasurableSet G) (hb : Bornology.IsBounded G) (w : ScalarField) :
    boundedAzimuthalLift hG hb w =ᵐ[volume] G.indicator (fun x => w x • rotationGenerator x) :=
  (bounded_generator_memLp hG hb w).coeFn_toLp

theorem azimuthalPart_eq_generator (x b : E 3) :
    azimuthalPart x b = angularCoefficient x b • rotationGenerator x := by
  ext i; fin_cases i <;> simp [azimuthalPart,angularCoefficient,unitCavityField,rotationGenerator,div_eq_mul_inv] <;> ring

theorem axisymmetric_closed : IsClosed {b : Field | Axisymmetric b} := by
  have he : {b : Field | Axisymmetric b} = ⋂ θ : ℝ, {b : Field | fieldRotation θ b = b} := by
    ext b; simp only [mem_ofPred_eq,mem_iInter,fieldRotation_fixed_iff,Axisymmetric]
  rw [he]; exact isClosed_iInter (fun θ => isClosed_eq (fieldRotation θ).continuous continuous_id)

/-- For arbitrary toroidal Dirichlet data already lifted to a physical graph
pair, there is a variational solution with a constant bulk source. Setting the
source to zero gives the harmonic Dirichlet problem in the same graph space. -/
theorem toroidal_variational_dirichlet {G : Set (E 3)} (geo : Geometry G) (source : ℝ) (b₀ j₀ : Field)
    (hg₀ : CurlGraph G b₀ j₀) (ha₀ : Axisymmetric b₀) :
    ∃ b j : Field, CurlGraph G b j ∧ Axisymmetric b ∧
      b =ᵐ[volume.restrict Gᶜ] b₀ ∧
      (∀ᵐ x ∂volume, ∃ a : ℝ, b x = b₀ x+a • rotationGenerator x) ∧
      ∀ v k : Field, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v →
        (∀ᵐ x ∂volume.restrict Gᶜ, v x = 0) →
        inner ℝ k j = source*(∫ x in G, angularCoefficient x (v x)) := by
  obtain ⟨L,_,hL⟩ := angular_current_operator G
  let A := L.comp (physicalComponent 2)
  let P := (boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded).comp A
  let pairMap := P.prod (ContinuousLinearMap.id ℝ Field)
  let S := (curlGraphSubmodule G).comap pairMap.toLinearMap ⊓ axisymmetricSubmodule.comap P.toLinearMap
  have hclosed : IsClosed (S : Set Field) :=
    ((isClosed_curlGraph G).preimage pairMap.continuous).inter (axisymmetric_closed.preimage P.continuous)
  have : CompleteSpace S := hclosed.completeSpace_coe
  have hi := memLp_indicator_const (μ := (volume : Measure (E 3))) 2 geo.isOpen.measurableSet.nullMeasurableSet
    (1:ℝ) (Or.inr geo.bounded.measure_lt_top.ne)
  let oneG : ScalarField := hi.toLp _
  let f := source • A.adjoint oneG
  let z := S.starProjection (f-j₀)
  have hz : z ∈ S := (S.orthogonalProjectionOnto (f-j₀)).property
  have hg : CurlGraph G (P z) z := hz.1
  have ha : Axisymmetric (P z) := hz.2
  have hp := boundedAzimuthalLift_ae geo.isOpen.measurableSet geo.bounded (A z)
  change P z =ᵐ[volume] _ at hp
  refine ⟨b₀+P z,j₀+z,(curlGraphSubmodule G).add_mem (x := (b₀,j₀)) (y := (P z,z)) hg₀ hg,
    axisymmetricSubmodule.add_mem ha₀ ha,?_,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae (s := Gᶜ) (Lp.coeFn_add b₀ (P z)),ae_restrict_of_ae (s := Gᶜ) hp,
      ae_restrict_mem geo.isOpen.measurableSet.compl] with x hx hy ho
    rw [hx]; change b₀ x+P z x = _; rw [hy,indicator_of_notMem ho,add_zero]
  · filter_upwards [Lp.coeFn_add b₀ (P z),hp] with x hx hy
    by_cases h : x ∈ G
    · refine ⟨A z x,?_⟩; rw [hx]; change b₀ x+P z x = _; rw [hy,indicator_of_mem h]
    · refine ⟨0,?_⟩; rw [hx]; change b₀ x+P z x = _; rw [hy,indicator_of_notMem h,zero_smul]
  · intro v k hk hrot htor hv
    have hrec := hL hk hrot
    change A k =ᵐ[volume] _ at hrec
    have hpk : P k = v := by
      apply Lp.ext
      have ht := azimuthalProjection_ae v
      rw [htor] at ht
      filter_upwards [boundedAzimuthalLift_ae geo.isOpen.measurableSet geo.bounded (A k),hrec,ht,(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hv] with x hx hy ht' hv'
      change P k x = _ at hx
      by_cases h : x ∈ G
      · rw [hx,indicator_of_mem h,hy,←azimuthalPart_eq_generator,←ht']
      · rw [hx,indicator_of_notMem h,hv' h]
    have hs : k ∈ S := ⟨show CurlGraph G (P k) k by rwa [hpk],show Axisymmetric (P k) by rwa [hpk]⟩
    have he : inner ℝ k z = inner ℝ k (f-j₀) := by
      dsimp only [z]; rw [←S.inner_starProjection_left_eq_right,S.starProjection_eq_self_iff.mpr hs]
    rw [inner_add_right,he,inner_sub_right]
    have hsource : inner ℝ k f = source*(∫ x in G, angularCoefficient x (v x)) := by
      dsimp only [f]; rw [real_inner_smul_right]; congr 1
      rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,←integral_indicator geo.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards [hi.coeFn_toLp,hrec] with x hx hy
      change oneG x = _ at hx
      by_cases h : x ∈ G <;> simp [hx,hy,h]
    linarith only [hsource]

theorem azimuthalTest_eq_generator (φ : Test ℝ) (x : E 3) :
    azimuthalTest φ x = φ x • rotationGenerator x := by
  ext i; fin_cases i
  · change -(x 1*φ x) = φ x*(-x 1); ring
  · change x 0*φ x = φ x*x 0; ring
  · change 0 = φ x*0; ring

theorem generator_azimuthal_fixed (x : E 3) (a : ℝ) :
    azimuthalPart x (a • rotationGenerator x) = a • rotationGenerator x := by
  rw [azimuthalPart_eq_generator]
  by_cases hr : rhoSquared3 x = 0
  · have hz : rotationGenerator x = 0 := norm_eq_zero.mp
      ((sq_eq_zero_iff.mp ((rotationGenerator_norm_sq x).trans hr)))
    simp [hz]
  · congr 1
    apply (div_eq_iff hr).mpr
    change x 0*(a*x 0)-x 1*(a*(-x 1)) = a*rhoSquared3 x
    unfold rhoSquared3; ring

theorem invariant_azimuthalTest_symmetry (φ : Test ℝ) (hr : ∀ θ x, φ (rotate θ x) = φ x) :
    Axisymmetric (testField (azimuthalTest φ)) := by
  intro θ
  filter_upwards [testField_eq_ae (azimuthalTest φ),(axialRotation_preserves_volume θ).quasiMeasurePreserving.ae
    (testField_eq_ae (azimuthalTest φ))] with x hx hy
  rw [hx,hy,azimuthalTest_eq_generator,azimuthalTest_eq_generator,hr]
  change _ = axialRotation θ (_ • _)
  rw [map_smul]; congr 1
  ext i; fin_cases i <;> change _ = rotate θ (rotationGenerator x) _ <;> simp [rotate,rotationGenerator] <;> ring

/-- The bulk torsion and harmonic problems have physical energy solutions on
every allowed geometry with arbitrary constant Dirichlet data on all selected
toroidal cavities and zero data on all other vacuum components. -/
theorem geometry_toroidal_variational_weight {G : Set (E 3)} (geo : Geometry G) {n : ℕ}
    (D : Fin n → Set (E 3)) (hc : ∀ i, D i ∈ vacuumComponents G) (ht : ∀ i, isToroidalCavity (D i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (values : Fin n → ℝ) (source : ℝ) :
    ∃ b j : Field, CurlGraph G b j ∧ Axisymmetric b ∧ azimuthalProjection b = b ∧
      (∀ i, CarriesMode (D i) b (values i)) ∧
      (∀ S ∈ vacuumComponents G, (∀ i, S ≠ D i) → ∀ᵐ x ∂volume.restrict S, b x = 0) ∧
      ∀ v k : Field, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v →
        (∀ᵐ x ∂volume.restrict Gᶜ, v x = 0) →
        inner ℝ k j = source*(∫ x in G, angularCoefficient x (v x)) := by
  obtain ⟨φ,tr,hd,hr⟩ := exists_invariant_matching_toroidal_test geo D hc (fun i => (ht i).1) hdis (fun i => (ht i).2) values
  let b₀ := testField (azimuthalTest φ)
  obtain ⟨b,j,hg,ha,hvac,hline,hparts⟩ := toroidal_variational_dirichlet geo source b₀ (azimuthalCurlField φ)
    (toroidal_test_graph geo tr hd) (invariant_azimuthalTest_symmetry φ hr)
  have hφ : b₀ =ᵐ[volume] fun x => φ x • rotationGenerator x :=
    (testField_eq_ae _).mono (fun x hx => hx.trans (azimuthalTest_eq_generator φ x))
  have hv {S} (hs : S ∈ vacuumComponents G) : b =ᵐ[volume.restrict S] b₀ :=
    ae_mono (Measure.restrict_mono (fun x hx hG => Set.disjoint_left.mp (vacuumComponent_open_disjoint hs).2 hG hx) (le_refl volume)) hvac
  refine ⟨b,j,hg,ha,?_,?_,?_,hparts⟩
  · apply Lp.ext
    filter_upwards [azimuthalProjection_ae b,hline,hφ] with x hp ⟨a,he⟩ hx
    rw [hp,he,hx,←add_smul,generator_azimuthal_fixed]
  · intro i
    filter_upwards [hv (hc i),ae_restrict_of_ae (s := D i) (testField_eq_ae (azimuthalTest φ)),
      ae_restrict_mem (vacuumComponent_open_disjoint (hc i)).1.measurableSet] with x hx hy hD
    exact hx.trans (hy.trans (azimuthalTest_cavity_value φ ((ht i).2 x hD) (tr.matching i x hD)))
  · intro S hs hh
    filter_upwards [hv hs,ae_restrict_of_ae (s := S) hφ,ae_restrict_mem (vacuumComponent_open_disjoint hs).1.measurableSet] with x hx hy hS
    rw [hx,hy,tr.other S hs hh x hS,zero_smul]

end Cowling.Weak
