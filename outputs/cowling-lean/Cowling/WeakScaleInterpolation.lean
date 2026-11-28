module

public import Cowling.WeakToroidalInterpolation
public import Cowling.WeakConductorEvolution
public import Cowling.WeakToroidalAdmissibility

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The circulation is bounded by radius times magnetic field strength. -/
theorem circulation_amplitude_bound (x v : E 3) : |toroidalAmplitude x v| ≤ ‖x‖*‖v‖ := by
  have hi : inner ℝ (rotationGenerator x) v = toroidalAmplitude x v := by
    simp [inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator,toroidalAmplitude]; ring
  have hn : ‖rotationGenerator x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [rotationGenerator_norm_sq,norm3_sq]
    unfold rhoSquared3; linarith only [sq_nonneg (x 2)]
  rw [←hi]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- The first moment of the entire toroidal field is controlled by any
regularized circulation test. The uniform radius contains every cavity. -/
theorem regularized_test_first_moment {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b → ∀ {h : ℝ} (hh : 0 < h),
      (∫ x, ‖azimuthalProjection b x‖) ≤ C*(h+‖b‖)*‖nonlinearToroidalTest hh b‖ := by
  obtain ⟨R,hR,hregion⟩ := toroidal_first_moment geo
  let U := closedBall (0:E 3) R
  let e : E 3 := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  have hχ : MemLp (U.indicator (fun _ => e)) 2 volume := memLp_indicator_const 2
    measurableSet_closedBall.nullMeasurableSet e (Or.inr isBounded_closedBall.measure_lt_top.ne)
  let χ := hχ.toLp _
  let C := 1+R+‖χ‖
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hR,norm_nonneg χ]
  refine ⟨C,hC,?_⟩
  intro b j hg hs h hh
  let v := azimuthalProjection b
  let F := nonlinearToroidalTest hh b
  let g := fun x => h*(‖χ x‖*‖F x‖)+R*(‖b x‖*‖F x‖)
  have hE : Integrable (fun x => ‖χ x‖*‖F x‖) := (Lp.memLp χ).norm.integrable_mul (Lp.memLp F).norm
  have hB : Integrable (fun x => ‖b x‖*‖F x‖) := (Lp.memLp b).norm.integrable_mul (Lp.memLp F).norm
  have hi : Integrable g := (hE.const_mul h).add (hB.const_mul R)
  have hpoint : ∀ᵐ x ∂volume, ‖v x‖ ≤ g x := by
    filter_upwards [hχ.coeFn_toLp,(hregion hg hs).1,nonlinearToroidalTest_ae hh b,azimuthalProjection_ae b] with x hχx houtside hFx hvx
    by_cases hx : x ∈ U
    · have hnx : ‖x‖ ≤ R := by simpa only [U,mem_closedBall,dist_zero_right] using hx
      have hχ₁ : ‖χ x‖ = 1 := by rw [show χ x = _ from hχx,indicator_of_mem hx,he]
      let A := toroidalAmplitude x (b x)
      let S := Real.sqrt (A^2+h^2)
      have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
      have hbound : S ≤ h+|A| := by
        nlinarith only [Real.sq_sqrt (show 0 ≤ A^2+h^2 by positivity),sq_abs A,mul_nonneg hh.le (abs_nonneg A),hh,hS,abs_nonneg A]
      have hv : v x = S • F x := by
        rw [show v x = _ from hvx,show F x = _ from hFx,azimuthalPart,toroidalTestValue,smul_smul]
        change A • _ = (S*(A/S)) • _
        field_simp
      have hA := (circulation_amplitude_bound x (b x)).trans (mul_le_mul_of_nonneg_right hnx (norm_nonneg _))
      rw [hv,norm_smul,Real.norm_of_nonneg hS.le]
      change S*‖F x‖ ≤ h*(‖χ x‖*‖F x‖)+R*(‖b x‖*‖F x‖)
      rw [hχ₁,one_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (hbound.trans (add_le_add_right hA h)) (norm_nonneg (F x))]
    · have hxR : R < ‖x‖ := by simpa [U,mem_closedBall,dist_zero_right,not_le] using hx
      rw [show v x = 0 from houtside hxR,norm_zero]
      dsimp [g]; positivity
  have hvi : Integrable (fun x => ‖v x‖) := hi.mono' (Lp.memLp v).aestronglyMeasurable.norm
    (hpoint.mono (fun x hx => by simpa using hx))
  have hsum := integral_mono_ae hvi hi hpoint
  change _ ≤ ∫ x, h*(‖χ x‖*‖F x‖)+R*(‖b x‖*‖F x‖) at hsum
  rw [integral_add (hE.const_mul h) (hB.const_mul R),integral_const_mul,integral_const_mul] at hsum
  have hcoef : h*‖χ‖+R*‖b‖ ≤ C*(h+‖b‖) := by
    dsimp [C]
    nlinarith only [hh,norm_nonneg b,mul_nonneg hh.le hR.le,mul_nonneg (norm_nonneg χ) (norm_nonneg b)]
  exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left (field_norm_product_integral_le χ F) hh.le)
    (mul_le_mul_of_nonneg_left (field_norm_product_integral_le b F) hR.le)).trans
      (by rw [←mul_assoc,←mul_assoc,←add_mul]; exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)))

/-- At bounded magnetic energy, every regularization scale at most one
detects the toroidal energy up to an arbitrarily small current contribution. -/
theorem regularized_test_interpolation {G : Set (E 3)} (geo : Geometry G) {ε U : ℝ} (he : 0 < ε) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b → ‖b‖ ≤ U →
      ∀ {h : ℝ} (hh : 0 < h), h ≤ 1 → ‖azimuthalProjection b‖^2 ≤ ε*‖j‖^2+C*‖nonlinearToroidalTest hh b‖^2 := by
  let d := ε/(1+‖meridionalProjection‖^2)
  have hd : 0 < d := div_pos he (by positivity)
  obtain ⟨K,hK,hinterp⟩ := bounded_graph_curl_interpolation hd
  obtain ⟨C,hC,hdetect⟩ := regularized_test_first_moment geo
  obtain ⟨R,_,hregion⟩ := toroidal_first_moment geo
  refine ⟨K*(C*(1+U))^2,mul_nonneg hK (sq_nonneg _),?_⟩
  intro b j hg hs hB h hh hh₁
  have hineq := hinterp (axisymmetric_component_graphs hg hs).1 R (hregion hg hs).1
  have hd' : d*‖meridionalProjection‖^2 ≤ ε := by
    have hid : d*(1+‖meridionalProjection‖^2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hid,hd,show d*(1+‖meridionalProjection‖^2) = d+d*‖meridionalProjection‖^2 by ring]
  have hcur := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (meridionalProjection.le_opNorm j)
  have hterm : d*‖meridionalProjection j‖^2 ≤ ε*‖j‖^2 := by
    apply (mul_le_mul_of_nonneg_left hcur hd.le).trans
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hd' (sq_nonneg _)
  have hobs := (hdetect hg hs hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hh₁ hB) (zero_le_one.trans hC)) (norm_nonneg _))
  have hsq := (sq_le_sq₀ (integral_nonneg (fun _ => norm_nonneg _))
    (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (by linarith)) (norm_nonneg _))).mpr hobs
  apply hineq.trans (add_le_add hterm _)
  apply (mul_le_mul_of_nonneg_left hsq hK).trans_eq
  ring

end Cowling.Weak
