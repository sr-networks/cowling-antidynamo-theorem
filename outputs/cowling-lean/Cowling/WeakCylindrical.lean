module

public import Cowling.WeakPoloidalDensity
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

/-! This change of variables identifies physical volume on radius and height
with the meridional measure of density 2πr. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Real Topology

namespace Cowling.Weak

def radiusHeight (x : E 3) : ℝ × ℝ := (Real.sqrt (rhoSquared3 x),x 2)

theorem radiusHeight_continuous : Continuous radiusHeight := by unfold radiusHeight rhoSquared3; fun_prop

/-- Splitting height from the two horizontal Cartesian coordinates preserves volume. -/
theorem heightCartesian_volume : MeasurePreserving (fun x : E 3 => (x 2,(x 0,x 1))) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  let f := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h₁ : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) f) := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_piFinTwo _)
  have h := h₂.comp (h₁.comp (PiLp.volume_preserving_ofLp (Fin 3)))
  convert! h using 1

/-- Integrating out the polar angle in each horizontal plane contributes the
circumference factor 2π. -/
theorem planar_radial_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p : ℝ × ℝ, f (Real.sqrt (p.1^2+p.2^2))) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (2*Real.pi) * (ENNReal.ofReal r*f r) := by
  let P := polarCoord
  rw [←lintegral_comp_polarCoord_symm]
  have he : (∫⁻ p in P.target, ENNReal.ofReal p.1 • f (Real.sqrt ((P.symm p).1^2+(P.symm p).2^2))) =
      ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1*f p.1 := by
    apply setLIntegral_congr_fun P.open_target.measurableSet
    intro p hp
    have hs : (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 = p.1^2 := by
      nlinarith only [congrArg (fun a => p.1^2*a) (Real.sin_sq_add_cos_sq p.2)]
    change ENNReal.ofReal p.1*f (Real.sqrt ((p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2)) = _
    rw [hs,Real.sqrt_sq (show 0 < p.1 from hp.1).le]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1*f p.1) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp measurable_fst)
  rw [he,Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro r
  simp [Real.volume_Ioo,sub_neg_eq_add,show (2:ℝ)*Real.pi = Real.pi+Real.pi by ring,mul_comm]

/-- The cylindrical formula holds for every nonnegative measurable meridional
profile, without an axis separation or a compact support hypothesis. -/
theorem cylindrical_lintegral (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : E 3, f (radiusHeight x)) =
      ENNReal.ofReal (2*Real.pi) * ∫⁻ p in meridianHalf, ENNReal.ofReal p.1*f p := by
  let F := fun p : ℝ × (ℝ × ℝ) => f (Real.sqrt (p.2.1^2+p.2.2^2), p.1)
  have hF : Measurable F := hf.comp (by fun_prop)
  rw [show (fun x => f (radiusHeight x)) = (fun x : E 3 => F (x 2,(x 0,x 1))) from rfl,
    heightCartesian_volume.lintegral_comp hF,Measure.volume_eq_prod,lintegral_prod F hF.aemeasurable]
  have hs (z : ℝ) := planar_radial_lintegral (fun r => f (r,z)) (hf.comp (measurable_id.prodMk measurable_const))
  change (∫⁻ z, ∫⁻ q : ℝ × ℝ, f (Real.sqrt (q.1^2+q.2^2),z)) = _
  simp_rw [hs]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1*f p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul hf
  have hhalf : meridianHalf = Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [meridianHalf]
  rw [hhalf,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ,lintegral_prod_symm _ hm.aemeasurable]
  rw [←lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr; intro z
  rw [lintegral_const_mul _ (by fun_prop)]

theorem radiusHeight_volume_map : Measure.map radiusHeight volume =
    ENNReal.ofReal (2*Real.pi) • (volume.restrict meridianHalf).withDensity (fun p => ENNReal.ofReal p.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf radiusHeight_continuous.measurable,cylindrical_lintegral f hf,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ENNReal.measurable_ofReal.comp measurable_fst) hf]
  rfl

theorem radiusHeight_quasi : QuasiMeasurePreserving radiusHeight volume (volume.restrict meridianHalf) :=
  ⟨radiusHeight_continuous.measurable, radiusHeight_volume_map ▸ (withDensity_absolutelyContinuous _ _).smul_left _⟩

/-- This field is the physical radial and vertical lift of two L² components
which already include the square root of the cylindrical weight. -/
def meridianVector (v : MeridianField) (x : E 3) : E 3 :=
  let p := radiusHeight x
  !₂[x 0/p.1 * v 0 p / Real.sqrt p.1, x 1/p.1 * v 0 p / Real.sqrt p.1, v 1 p / Real.sqrt p.1]

theorem meridianVector_measurable (v : MeridianField) : Measurable (meridianVector v) := by
  have h (i : Fin 2) := (Lp.stronglyMeasurable (v i)).measurable.comp radiusHeight_continuous.measurable
  have hr := radiusHeight_continuous.fst.measurable
  have hs := (Real.continuous_sqrt.comp radiusHeight_continuous.fst).measurable
  apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
  apply measurable_pi_iff.mpr; intro i
  fin_cases i
  · exact (((by fun_prop : Measurable fun x : E 3 => x 0).div hr).mul (h 0)).div hs
  · exact (((by fun_prop : Measurable fun x : E 3 => x 1).div hr).mul (h 0)).div hs
  · exact (h 1).div hs

theorem meridianVector_norm_sq (v : MeridianField) (x : E 3) :
    ‖meridianVector v x‖^2 = ((v 0 (radiusHeight x))^2+(v 1 (radiusHeight x))^2)/(radiusHeight x).1 := by
  let p := radiusHeight x
  have hr : 0 ≤ p.1 := Real.sqrt_nonneg _
  have he : p.1^2 = x 0^2+x 1^2 := Real.sq_sqrt (by dsimp [rhoSquared3]; positivity)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (x 0/p.1*v 0 p/Real.sqrt p.1)^2+(x 1/p.1*v 0 p/Real.sqrt p.1)^2+(v 1 p/Real.sqrt p.1)^2 = ((v 0 p)^2+(v 1 p)^2)/p.1
  by_cases hz : p.1 = 0
  · simp [hz]
  have hroot := Real.sq_sqrt hr
  simp only [div_pow,mul_pow,hroot]
  field_simp
  nlinarith only [congrArg (fun z => z*((v 0 p)^2)) he]

theorem meridianVector_energy (v : MeridianField) :
    (∫⁻ x : E 3, ENNReal.ofReal (‖meridianVector v x‖^2)) = ENNReal.ofReal (2*Real.pi*‖v‖^2) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict meridianHalf
  let e := fun p => (v 0 p)^2+(v 1 p)^2
  have hem : Measurable e := ((Lp.stronglyMeasurable (v 0)).measurable.pow_const 2).add
    ((Lp.stronglyMeasurable (v 1)).measurable.pow_const 2)
  have hi (i : Fin 2) := (memLp_two_iff_integrable_sq (Lp.memLp (v i)).aestronglyMeasurable).mp (Lp.memLp (v i))
  have hn : ∫ p, e p ∂μ = ‖v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,real_L2_norm_sq,real_L2_norm_sq]; exact integral_add (hi 0) (hi 1)
  have h (p : ℝ × ℝ) (hp : p ∈ meridianHalf) :
      ENNReal.ofReal p.1*ENNReal.ofReal (e p/p.1) = ENNReal.ofReal (e p) := by
    have hr : 0 < p.1 := hp
    rw [←ENNReal.ofReal_mul hr.le]; congr 1; field_simp
  have hie : Integrable e μ := (hi 0).add (hi 1)
  have hnon : 0 ≤ᵐ[μ] e := ae_of_all _ (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp_rw [meridianVector_norm_sq]
  change (∫⁻ x : E 3, (fun p : ℝ × ℝ => ENNReal.ofReal (e p/p.1)) (radiusHeight x)) = _
  rw [cylindrical_lintegral (fun p : ℝ × ℝ => ENNReal.ofReal (e p/p.1)) (ENNReal.measurable_ofReal.comp (hem.div measurable_fst)),
    setLIntegral_congr_fun isOpen_meridianHalf.measurableSet h,
    ←ofReal_integral_eq_lintegral_ofReal hie hnon,
    hn,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi)]

theorem meridianVector_memLp (v : MeridianField) : MemLp (meridianVector v) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (meridianVector_measurable v).aestronglyMeasurable).2
  refine ⟨((meridianVector_measurable v).norm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg ‖meridianVector v x‖)),meridianVector_energy]
  exact ENNReal.ofReal_lt_top

def meridianLiftField (v : MeridianField) : Field := (meridianVector_memLp v).toLp _

theorem meridianLiftField_norm (v : MeridianField) : ‖meridianLiftField v‖^2 = 2*Real.pi*‖v‖^2 := by
  let b := meridianLiftField v
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b)
  have he : ‖b‖^2 = ∫ x, ‖b x‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (ae_of_all _ (fun x => real_inner_self_eq_norm_sq _))
  have hfun : (fun x => ENNReal.ofReal (‖b x‖^2)) =ᵐ[volume] fun x => ENNReal.ofReal (‖meridianVector v x‖^2) :=
    (meridianVector_memLp v).coeFn_toLp.mono (fun _ h => congrArg (fun y => ENNReal.ofReal (‖y‖^2)) h)
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp
  change ENNReal.ofReal (‖b‖^2) = _
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => sq_nonneg _)),lintegral_congr_ae hfun,meridianVector_energy]

theorem meridianLiftField_ae (v : MeridianField) : meridianLiftField v =ᵐ[volume] meridianVector v :=
  (meridianVector_memLp v).coeFn_toLp

/-- The meridional lift is continuous and linear on equivalence classes of fields. -/
def meridianFieldLift : MeridianField →L[ℝ] Field := by
  let L : MeridianField →ₗ[ℝ] Field := {
    toFun := meridianLiftField
    map_add' := by
      intro u v
      have ha (i : Fin 2) : ∀ᵐ x ∂volume, (u+v) i (radiusHeight x) = u i (radiusHeight x)+v i (radiusHeight x) :=
        radiusHeight_quasi.ae (Lp.coeFn_add (u i) (v i))
      apply Lp.ext
      filter_upwards [meridianLiftField_ae (u+v),meridianLiftField_ae u,meridianLiftField_ae v,
        Lp.coeFn_add (meridianLiftField u) (meridianLiftField v),ha 0,ha 1] with x h h₁ h₂ h₃ h₀ h₄
      rw [h,h₃,Pi.add_apply,h₁,h₂]
      unfold meridianVector
      dsimp only
      rw [h₀,h₄]
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro k v
      have ha (i : Fin 2) : ∀ᵐ x ∂volume, (k • v) i (radiusHeight x) = k*v i (radiusHeight x) :=
        radiusHeight_quasi.ae (Lp.coeFn_smul k (v i))
      apply Lp.ext
      filter_upwards [meridianLiftField_ae (k • v),meridianLiftField_ae v,
        Lp.coeFn_smul k (meridianLiftField v),ha 0,ha 1] with x h h₁ h₂ h₀ h₃
      change meridianLiftField (k • v) x = (k • meridianLiftField v) x
      rw [h,h₂,Pi.smul_apply,h₁]
      unfold meridianVector
      dsimp only
      rw [h₀,h₃]
      ext i
      fin_cases i <;> simp <;> ring }
  apply L.mkContinuous (Real.sqrt (2*Real.pi))
  intro v
  change ‖meridianLiftField v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [meridianLiftField_norm,mul_pow,Real.sq_sqrt (by positivity)]

/-- The physical meridional curl acts on signed energy jets. On a smooth compact
potential its two weighted components are the axial and radial scalar derivatives
in the standard cylindrical curl formula. -/
def cylindricalCurl : poloidalEnergySpace →L[ℝ] Field :=
  meridianFieldLift.comp (meridionalCurlMap.comp poloidalEnergySpace.subtypeL)

theorem cylindricalCurl_energy (u : poloidalEnergySpace) :
    ‖cylindricalCurl u‖^2 = 2*Real.pi*(‖u.val 0‖^2+‖u.val 1‖^2+‖u.val 2‖^2) := by
  change ‖meridianLiftField (meridionalCurl u.val)‖^2 = _
  rw [meridianLiftField_norm,meridionalCurl_energy u.property]

/-- Every physical field has a unique energy potential characterized by its
pairings with all meridional curls. The recovery operator is linear and bounded. -/
theorem cylindrical_energy_potential_operator :
    ∃ P : Field →L[ℝ] poloidalEnergySpace, ‖P‖ ≤ 1 ∧
      (∀ u, P (cylindricalCurl u) = u) ∧
      ∀ b v, inner ℝ (cylindricalCurl (P b)) (cylindricalCurl v) = inner ℝ b (cylindricalCurl v) := by
  let _ : CompleteSpace poloidalEnergySpace := poloidalTestCore.isClosed_topologicalClosure.completeSpace_coe
  have h (u : poloidalEnergySpace) : ‖u‖ ≤ ‖cylindricalCurl u‖ := by
    apply (meridionalCurl_controls_jet u.property).trans
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change _ ≤ ‖meridianLiftField (meridionalCurl u.val)‖^2
    rw [meridianLiftField_norm]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.two_le_pi] : 1 ≤ 2*Real.pi)
  obtain ⟨L,hL,hrec⟩ := exists_test_contraction cylindricalCurl.toLinearMap
    (LinearMap.id (R := ℝ) (M := poloidalEnergySpace)) h
  let K := (LinearMap.range cylindricalCurl.toLinearMap).topologicalClosure
  let _ : CompleteSpace K := (LinearMap.range cylindricalCurl.toLinearMap).isClosed_topologicalClosure.completeSpace_coe
  have hmem (v) : cylindricalCurl v ∈ K :=
    (LinearMap.range cylindricalCurl.toLinearMap).le_topologicalClosure ⟨v,rfl⟩
  refine ⟨L.comp K.starProjection,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) zero_le_one))
  · intro u
    change L (K.starProjection (cylindricalCurl u)) = _
    rw [K.starProjection_eq_self_iff.mpr (hmem u)]
    exact hrec u
  · intro b v
    have hclosed : IsClosed {x : Field | cylindricalCurl (L x) = x} :=
      isClosed_eq (cylindricalCurl.continuous.comp L.continuous) continuous_id
    have hfix : cylindricalCurl (L (K.starProjection b)) = K.starProjection b := by
      apply closure_minimal _ hclosed (K.orthogonalProjectionOnto b).property
      rintro _ ⟨u,rfl⟩
      change cylindricalCurl (L (cylindricalCurl.toLinearMap u)) = _
      rw [hrec]; rfl
    change inner ℝ (cylindricalCurl (L (K.starProjection b))) _ = _
    rw [hfix,K.inner_starProjection_left_eq_right,K.starProjection_eq_self_iff.mpr (hmem v)]

/-- Every weak Faraday solution has a continuous variational poloidal potential
in the actual signed meridional energy space. Its positive part above any multiple
of the transmission barrier is an admissible spatial comparison test. -/
theorem solution_cylindrical_energy_potential {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧
      (∀ t, ‖u t‖ ≤ ‖B t‖ ∧ ∀ v, inner ℝ (cylindricalCurl (u t)) (cylindricalCurl v) =
        inner ℝ (B t) (cylindricalCurl v)) ∧
      ∃ H : PoloidalJet, RepresentsPoloidalJet (fun p => transmissionBarrier k d p.1 p.2) H ∧
        ∀ t a : ℝ, positivePoloidalJet ((u t).val-a • H) ∈ positivePoloidalTests ∧
          poloidalJetPair ((u t).val-a • H) (positivePoloidalJet ((u t).val-a • H)) =
            poloidalJetPair (positivePoloidalJet ((u t).val-a • H)) (positivePoloidalJet ((u t).val-a • H)) := by
  obtain ⟨P,hP,_,h⟩ := cylindrical_energy_potential_operator
  obtain ⟨H,hH,hpos⟩ := transmission_barrier_positive_part hk hd
  exact ⟨fun t => P (B t),P.continuous.comp_continuousOn sol.continuous,fun t =>
    ⟨(P.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _)),h _⟩,
    H,hH,fun t => hpos _ (P (B t)).property⟩

theorem cylindricalCurl_pair (u v : poloidalEnergySpace) :
    inner ℝ (cylindricalCurl u) (cylindricalCurl v) = (2*Real.pi)*poloidalJetPair u.val v.val := by
  have h := cylindricalCurl_energy (u+v)
  rw [map_add,norm_add_sq_real,cylindricalCurl_energy u,cylindricalCurl_energy v] at h
  change _ = 2*Real.pi*(‖u.val 0+v.val 0‖^2+‖u.val 1+v.val 1‖^2+‖u.val 2+v.val 2‖^2) at h
  simp only [norm_add_sq_real] at h
  rw [poloidalJetPair,Fin.sum_univ_three]
  linarith only [h]

theorem cylindrical_energy_potential_unique {b : Field} {u v : poloidalEnergySpace}
    (hu : ∀ j, inner ℝ (cylindricalCurl u) (cylindricalCurl j) = inner ℝ b (cylindricalCurl j))
    (hv : ∀ j, inner ℝ (cylindricalCurl v) (cylindricalCurl j) = inner ℝ b (cylindricalCurl j)) : u = v := by
  have he := (hu (u-v)).trans (hv (u-v)).symm
  have hz : inner ℝ (cylindricalCurl (u-v)) (cylindricalCurl (u-v)) = 0 := by
    conv_lhs => lhs; rw [map_sub]
    rw [inner_sub_left,he,sub_self]
  obtain ⟨P,_,hP,_⟩ := cylindrical_energy_potential_operator
  have h := congrArg P (inner_self_eq_zero.mp hz)
  simpa [hP] using sub_eq_zero.mp (show u-v=0 by simpa [hP] using h)

end Cowling.Weak
