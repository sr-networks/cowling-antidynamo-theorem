module

public import Cowling.WeakGeneralMeridionalDecay
public import Cowling.WeakToroidalRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

theorem integral_test_divergence (X : Test (E 3)) : (∫ x, divergence X x) = 0 := by
  let F := fun i => coordTest X i
  have hi (i) : Integrable (fun x => spatialPartial i (F i) x) :=
    (partialTest i (F i)).contDiff.continuous.integrable_of_hasCompactSupport (partialTest i (F i)).hasCompactSupport
  have hz (i) : (∫ x, spatialPartial i (F i) x) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : E 3 => (1:ℝ)) (g := (F i : E 3 → ℝ)) (v := cartesianBasis i)
      (by simp) (by simpa only [one_mul,spatialPartial,cartesianBasis] using hi i)
      (by simpa using (F i).contDiff.continuous.integrable_of_hasCompactSupport (F i).hasCompactSupport)
      (fun _ _ => differentiableAt_const _) (fun x _ => (F i).contDiff.differentiable (by simp) x)
    simpa [spatialPartial,cartesianBasis] using h
  change (∫ x, ∑ i, spatialPartial i (F i) x) = 0
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [hz,Finset.sum_const_zero]

/-- The constant test weight counts the unsigned toroidal circulation in the
conductor and in every cavity with equal weight. -/
def unitCirculationWeight (G : Set (E 3)) : ToroidalTestWeight G where
  value := fun _ => 1
  grad := fun _ => 0
  bound := 1
  value_measurable := measurable_const
  grad_measurable := measurable_const
  value_bound := by simp
  grad_bound := by simp
  weakGradient := fun X => by simp [integral_test_divergence]
  angular := by simp
  vacuum := by simp

/-- Off the axis, meridional transport of a meridional field is orthogonal
to the meridional current. Only rotation contributes to this part of the power. -/
theorem meridional_pair_rotation (c : Coefficients) (t : ℝ) (x b j : E 3) (hx : rhoSquared3 x ≠ 0) :
    inner ℝ (cross3 (c.velocity t x) (b-azimuthalPart x b)) (j-azimuthalPart x j) =
      inner ℝ (j-azimuthalPart x j) (c.omega (t,x) • cross3 (rotationGenerator x) b) := by
  have hr : x 0^2+x 1^2 ≠ 0 := hx
  simp [cross3,inner_eq_dot,dot,Fin.sum_univ_three,azimuthalPart,unitCavityField,toroidalAmplitude,
    rotationGenerator,rhoSquared3,Coefficients.velocity]
  field_simp [hr]
  ring

/-- For the constant weight, the entire remainder after absorption is the
physical rotational power. Its bound includes the forcing at all cavity nodes. -/
theorem unit_weight_remainder_bound {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a M L : ℝ}, 0 < a → a ≤ M → 0 ≤ L →
      ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J → Axisymmetric (B 0) →
        ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ ε > (0:ℝ),
          (∫ x in G, toroidalRemainderDensity (unitCirculationWeight G) ε c t x (B t x) (J t x)) ≤
            C*L*‖meridionalProjection (B t)‖ := by
  obtain ⟨C,hC,h⟩ := solution_nonlinear_rotational_power_bound geo
  refine ⟨C,hC,?_⟩
  intro a M L ha hM hL c hc B J sol hs
  filter_upwards [h ha hM hL hc sol hs] with t ht
  intro ε he
  let W := unitCirculationWeight G
  have hp := ht W (fun _ => 1) (fun _ _ _ => ae_of_all _ (fun _ => rfl)) he
  have haxis : ∀ᵐ x ∂volume, rhoSquared3 x ≠ 0 := by
    filter_upwards [radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx
    exact (Real.sqrt_pos.mp (show 0 < Real.sqrt (rhoSquared3 x) from hx)).ne'
  have heq : (∫ x in G, toroidalRemainderDensity W ε c t x (B t x) (J t x)) =
      ∫ x in G, inner ℝ (weightedToroidalCurrent W he (B t) (J t) x)
        (c.omega (t,x) • cross3 (rotationGenerator x) (B t x)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := G) haxis,
      ae_restrict_of_ae (s := G) (weightedToroidalCurrent_ae W he (B t) (J t))] with x hx hcur
    rw [hcur]
    simp only [W,unitCirculationWeight,toroidalRemainderDensity,one_mul,one_smul,
      show ∀ v : E 3, cross3 0 v = 0 from fun v => by ext i; fin_cases i <;> simp [cross3],
      add_zero,inner_zero_right,toroidalTestCurrent,real_inner_smul_left,meridional_pair_rotation c t x _ _ hx]
  rw [heq]
  exact (le_abs_self _).trans (by simpa only [W,unitCirculationWeight,one_mul] using hp)

/-- This mass integrates the absolute physical circulation over the whole space
with angular measure, including every enclosed vacuum circulation. -/
def unsignedCirculation (b : Field) : ℝ := ∫ x, |physicalCirculation b x| ∂angularMeasure

/-- On graph fields the initial unsigned mass is controlled by the physical
current, with a single constant for the conductor and all its cavities. -/
theorem unsigned_circulation_current_bound {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b →
      Integrable (fun x => |physicalCirculation b x|) angularMeasure ∧ unsignedCirculation b ≤ C*‖j‖ := by
  obtain ⟨R,_,hR⟩ := toroidal_first_moment geo
  let D : Set (E 3) := Metric.closedBall 0 R
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hfinite : volume D ≠ ⊤ := Metric.isBounded_closedBall.measure_lt_top.ne
  let w := regionUnit D
  have hw : w =ᵐ[volume] D.indicator (fun _ => (1:ℝ)) := by
    dsimp only [w,regionUnit]
    rw [dite_eq_left ⟨hD,hfinite⟩]
    exact (memLp_indicator_const 2 hD.nullMeasurableSet (1:ℝ) (Or.inr hfinite)).coeFn_toLp
  refine ⟨‖w‖,norm_nonneg _,?_⟩
  intro b j hg hs
  obtain ⟨hi,hb⟩ := physical_unsigned_mass_current_bound hg hs w
  have he : (fun x => w x*|physicalCirculation b x|) =ᵐ[angularMeasure] fun x => |physicalCirculation b x| := by
    filter_upwards [angularMeasure_absolutelyContinuous.ae_le hw,angularMeasure_absolutelyContinuous.ae_le (hR hg hs).1,
      angularMeasure_absolutelyContinuous.ae_le (azimuthalProjection_ae b),circulationField_ae b,
      angularMeasure_absolutelyContinuous.ae_le (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))]
      with x hwx hz hp hA hr
    change physicalCirculation b x = toroidalAmplitude x (b x) at hA
    by_cases h : x ∈ D
    · simp [hwx,h]
    have hnorm : R < ‖x‖ := lt_of_not_ge (by simpa [D,Metric.mem_closedBall] using h)
    have hp₀ : toroidalAmplitude x (b x) • unitCavityField x = 0 := hp.symm.trans (hz hnorm)
    have hnon : unitCavityField x ≠ 0 := by
      intro hc
      have hn := unitCavityField_norm_sq x
      rw [hc,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hn
      exact (inv_pos.mpr (Real.sqrt_pos.mp (show 0 < Real.sqrt (rhoSquared3 x) from hr))).ne' hn.symm
    have h₀ : toroidalAmplitude x (b x) = 0 := (smul_eq_zero.mp hp₀).resolve_right hnon
    simp [hA,h₀]
  refine ⟨hi.congr he,?_⟩
  have hv := hb.trans (mul_le_mul_of_nonneg_left (physicalComponent_norm 2 j) (norm_nonneg w))
  rw [integral_congr_ae he] at hv
  exact (le_abs_self _).trans hv

/-- Regularization recovers the actual unsigned mass at every axisymmetric
graph field, with no extra time or interface regularity. -/
theorem unit_weight_mass_limit {G : Set (E 3)} (geo : Geometry G) {b j : Field} (hg : CurlGraph G b j)
    (hs : Axisymmetric b) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hz : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => weightedMass angularMeasure (ε n) (unitCirculationWeight G).value (physicalCirculation b))
      atTop (𝓝 (unsignedCirculation b)) := by
  obtain ⟨_,_,h⟩ := unsigned_circulation_current_bound geo
  have hi := (h hg hs).1
  simpa only [weightedMass,unsignedCirculation,unitCirculationWeight,one_mul] using
    (weighted_unsigned_mass_limit (μ := angularMeasure) (W := fun _ => (1:ℝ)) he hz
      (Lp.memLp (physicalCirculation b)).aestronglyMeasurable aestronglyMeasurable_const (by simpa using hi))

end Cowling.Weak
