module

public import Cowling.WeakPoloidalAmpere
public import Cowling.WeakToroidalTraces

@[expose] public section

/-! These operators split whole-space magnetic energy into its pointwise meridional
and azimuthal components. They act on equivalence classes of physical fields. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Cowling.Weak

/-- Multiplying the unit cavity field by the circulation extracts the azimuthal vector. -/
def azimuthalPart (x b : E 3) : E 3 := toroidalAmplitude x b • unitCavityField x

theorem inner_unitCavityField (x b : E 3) :
    inner ℝ b (unitCavityField x) = toroidalAmplitude x b / rhoSquared3 x := by
  rw [inner_eq_dot,dot,Fin.sum_univ_three]
  change b 0*(-x 1/rhoSquared3 x)+b 1*(x 0/rhoSquared3 x)+b 2*0 = _
  unfold toroidalAmplitude
  ring

theorem azimuthalPart_orthogonal (x b : E 3) :
    inner ℝ (b-azimuthalPart x b) (azimuthalPart x b) = 0 := by
  rw [inner_sub_left,azimuthalPart,real_inner_smul_right,inner_unitCavityField,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,unitCavityField_norm_sq]
  ring

theorem azimuthalPart_energy (x b : E 3) :
    ‖b-azimuthalPart x b‖^2 + ‖azimuthalPart x b‖^2 = ‖b‖^2 := by
  have h := norm_add_sq_real (b-azimuthalPart x b) (azimuthalPart x b)
  rw [sub_add_cancel,azimuthalPart_orthogonal] at h
  linarith only [h]

theorem azimuthalPart_norm_le (x b : E 3) : ‖azimuthalPart x b‖ ≤ ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [azimuthalPart_energy x b,sq_nonneg ‖b-azimuthalPart x b‖]

theorem azimuthalPart_memLp (b : Field) :
    MemLp (fun x => azimuthalPart x (b x)) 2 volume := by
  apply (Lp.memLp b).norm.mono' _ (ae_of_all _ (fun x => azimuthalPart_norm_le x (b x)))
  have hb := (Lp.stronglyMeasurable b).measurable
  have hc (i : Fin 3) := (by fun_prop : Measurable fun x : E 3 => x i).comp hb
  have hA : Measurable (fun x => toroidalAmplitude x (b x)) :=
    ((by fun_prop : Measurable fun x : E 3 => x 0).mul (hc 1)).sub
      ((by fun_prop : Measurable fun x : E 3 => x 1).mul (hc 0))
  have hu : Measurable unitCavityField := by
    apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp [rhoSquared3] <;> fun_prop
  exact (hA.smul hu).aestronglyMeasurable

/-- The azimuthal projection is a contraction on the physical magnetic Hilbert space. -/
def azimuthalProjection : Field →L[ℝ] Field := by
  let F (b : Field) := (azimuthalPart_memLp b).toLp _
  have hF (b : Field) : F b =ᵐ[volume] fun x => azimuthalPart x (b x) :=
    (azimuthalPart_memLp b).coeFn_toLp
  let L : Field →ₗ[ℝ] Field := {
    toFun := F
    map_add' := by
      intro a b
      apply Lp.ext
      filter_upwards [hF (a+b),hF a,hF b,Lp.coeFn_add a b,Lp.coeFn_add (F a) (F b)] with x h ha hb hab hsum
      rw [h,hab,hsum,Pi.add_apply,Pi.add_apply,ha,hb]
      unfold azimuthalPart
      rw [←add_smul]; congr 1
      simp [toroidalAmplitude]; ring
    map_smul' := by
      intro k a
      apply Lp.ext
      filter_upwards [hF (k • a),hF a,Lp.coeFn_smul k a,Lp.coeFn_smul k (F a)] with x h ha hk hsum
      change F (k • a) x = (k • F a) x
      rw [h,hk,hsum,Pi.smul_apply,Pi.smul_apply,ha]
      unfold azimuthalPart
      rw [smul_smul]; congr 1
      simp [toroidalAmplitude]; ring }
  apply L.mkContinuous 1
  intro b
  rw [one_mul]
  change ‖F b‖ ≤ ‖b‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hF b] with x hx
  rw [hx]
  exact azimuthalPart_norm_le x (b x)

theorem azimuthalProjection_ae (b : Field) :
    azimuthalProjection b =ᵐ[volume] fun x => azimuthalPart x (b x) :=
  (azimuthalPart_memLp b).coeFn_toLp

/-- The complement of the azimuthal projection keeps the radial and vertical components. -/
def meridionalProjection : Field →L[ℝ] Field := ContinuousLinearMap.id ℝ Field - azimuthalProjection

theorem meridionalProjection_ae (b : Field) :
    meridionalProjection b =ᵐ[volume] fun x => b x-azimuthalPart x (b x) := by
  filter_upwards [Lp.coeFn_sub b (azimuthalProjection b),azimuthalProjection_ae b] with x h hA
  change (b-azimuthalProjection b) x = _
  rw [h,Pi.sub_apply,hA]

theorem physical_component_energy_split (b : Field) :
    ‖meridionalProjection b‖^2 + ‖azimuthalProjection b‖^2 = ‖b‖^2 := by
  have h : inner ℝ (meridionalProjection b) (azimuthalProjection b) = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [meridionalProjection_ae b,azimuthalProjection_ae b] with x hm ha
    change inner ℝ _ _ = 0
    rw [hm,ha,azimuthalPart_orthogonal]
  have he := norm_add_sq_real (meridionalProjection b) (azimuthalProjection b)
  change ‖b-azimuthalProjection b+azimuthalProjection b‖^2 = _ at he
  rw [sub_add_cancel,h] at he
  linarith only [he]

theorem meridianVector_azimuthalPart_orthogonal (x b : E 3) (v : MeridianField) :
    inner ℝ (azimuthalPart x b) (meridianVector v x) = 0 := by
  rw [azimuthalPart,real_inner_smul_left,real_inner_comm,inner_unitCavityField]
  have h : toroidalAmplitude x (meridianVector v x) = 0 := by
    unfold toroidalAmplitude meridianVector
    dsimp only
    change x 0*(x 1/(radiusHeight x).1*v 0 (radiusHeight x)/Real.sqrt (radiusHeight x).1)-
      x 1*(x 0/(radiusHeight x).1*v 0 (radiusHeight x)/Real.sqrt (radiusHeight x).1) = 0
    ring
  rw [h,zero_div,mul_zero]

theorem cylindricalCurl_orthogonal_azimuthal (b : Field) (v : poloidalEnergySpace) :
    inner ℝ (azimuthalProjection b) (cylindricalCurl v) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [azimuthalProjection_ae b,meridianLiftField_ae (meridionalCurl v.val)] with x ha hc
  change inner ℝ (azimuthalProjection b x) (meridianLiftField (meridionalCurl v.val) x) = 0
  rw [ha,hc,meridianVector_azimuthalPart_orthogonal]

/-- The recovered curl equals the physical meridional projection precisely when that
projection belongs to the closed space generated by signed meridional curls. -/
theorem recovered_curl_eq_meridional_iff {b : Field} {u : poloidalEnergySpace}
    (hu : ∀ v, inner ℝ (cylindricalCurl u) (cylindricalCurl v) = inner ℝ b (cylindricalCurl v)) :
    cylindricalCurl u = meridionalProjection b ↔
      meridionalProjection b ∈ closure (Set.range cylindricalCurl) := by
  obtain ⟨P,_,hleft,hpair⟩ := cylindrical_energy_potential_operator
  constructor
  · intro h
    exact subset_closure ⟨u,h⟩
  · intro h
    have hf : cylindricalCurl (P (meridionalProjection b)) = meridionalProjection b := by
      apply closure_minimal _ (isClosed_eq (cylindricalCurl.continuous.comp P.continuous) continuous_id) h
      rintro _ ⟨v,rfl⟩
      change cylindricalCurl (P (cylindricalCurl v)) = _
      rw [hleft]; rfl
    have he (v : poloidalEnergySpace) : inner ℝ (cylindricalCurl (P (meridionalProjection b))) (cylindricalCurl v) =
        inner ℝ b (cylindricalCurl v) := by
      rw [hpair]
      change inner ℝ (b-azimuthalProjection b) _ = _
      rw [inner_sub_left,cylindricalCurl_orthogonal_azimuthal,sub_zero]
    rw [cylindrical_energy_potential_unique hu he,hf]

end Cowling.Weak
