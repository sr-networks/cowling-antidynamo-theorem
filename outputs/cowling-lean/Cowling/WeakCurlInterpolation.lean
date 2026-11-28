module
public import Cowling.WeakCurlSobolev
public import Cowling.WeakRotationalForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function Metric
open scoped Topology
namespace Cowling.Weak

/-- A boundedly supported graph field admits smooth solenoidal approximants
in the field and curl norms with one common bound on their support. -/
theorem bounded_graph_approximation {G : Set (E 3)} {b j : Field} (hg : CurlGraph G b j)
    {R : ℝ} (hb : ∀ᵐ x ∂volume, R < ‖x‖ → b x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ f : Test (E 3), (∀ x, divergence f x = 0) ∧ (∀ x, R+1 < ‖x‖ → f x = 0) ∧
      ‖testField f-b‖ ≤ ε ∧ ‖testField (curlTest f)-j‖ ≤ ε := by
  obtain ⟨r,hr,hf⟩ := smoothField_approximation_radius b he
  obtain ⟨s,hs,hj⟩ := smoothField_approximation_radius j he
  obtain ⟨κ,hk,hK,hpos,hu,hκ,_⟩ := exists_radial_kernel _ (lt_min (lt_min hr hs) zero_lt_one)
  have hs₀ := hκ.trans (ball_subset_ball (min_le_left ..))
  obtain ⟨hf',hf''⟩ := hf κ hk hK hpos hu (hs₀.trans (ball_subset_ball (min_le_left ..)))
  obtain ⟨hj',hj''⟩ := hj κ hk hK hpos hu (hs₀.trans (ball_subset_ball (min_le_right ..)))
  have hout x (hx : R+1 < ‖x‖) : smoothField κ b x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hb] with y hy
    by_cases hk' : κ (x-y) = 0
    · change κ (x-y) • b y = 0; rw [hk',zero_smul]
    · have h₁ := (hκ.trans (ball_subset_ball (min_le_right ..))) hk'
      rw [mem_ball,dist_zero_right] at h₁
      have ht := norm_add_le (x-y) y
      rw [sub_add_cancel] at ht
      change κ (x-y) • b y = 0
      rw [hy (by linarith),smul_zero]
  have hcomp : HasCompactSupport (smoothField κ b) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 3) (R+1))
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hx (hout x h))
  let f : Test (E 3) := ⟨smoothField κ b,hK.contDiff_convolution_right _ ((Lp.memLp b).locallyIntegrable (by norm_num)) hk,
    hcomp,subset_univ _⟩
  have heq : testField f = hf'.toLp _ := Lp.ext ((testField_eq_ae f).trans hf'.coeFn_toLp.symm)
  have hjEq : testField (curlTest f) = hj'.toLp _ := by
    apply Lp.ext
    filter_upwards [testField_eq_ae (curlTest f),hj'.coeFn_toLp] with x hc hl
    rw [hc,hl,curlTest_apply]; exact smoothField_curl hg hk hK x
  exact ⟨f,convolution_solenoidal b hg.solenoidal hk hK,hout,heq ▸ hf'',hjEq ▸ hj''⟩

theorem testField_norm_sq (f : Test (E 3)) : ‖testField f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [←field_energy_integral]
  exact integral_congr_ae ((testField_eq_ae f).mono (fun x h => congrArg (fun z => ‖z‖^2) h))

/-- For each truncation level the same estimate as for smooth fields holds for
every boundedly supported finite-energy field in the global curl graph. -/
theorem bounded_graph_curl_truncation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Set (E 3)} {b j : Field}, CurlGraph G b j →
      ∀ R : ℝ, (∀ᵐ x ∂volume, R < ‖x‖ → b x = 0) → ∀ h : ℝ, 0 < h →
        ‖b‖^2 ≤ h*(∫ x, ‖b x‖)+C*(‖j‖^2)^3/h^4 := by
  obtain ⟨C,hC,hs⟩ := smooth_curl_truncation
  refine ⟨C,hC,?_⟩
  intro G b j hg R hR h hh
  let U := closedBall (0 : E 3) (R+1)
  obtain ⟨V,hV,hb⟩ := bounded_region_norm_integral (G := U) measurableSet_closedBall isBounded_closedBall
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hep (n) : 0 < ε n := by dsimp [ε]; positivity
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hd hsup hconv hj using (fun n => bounded_graph_approximation hg hR (hep n))
  let F := fun n => testField (f n)
  let J := fun n => testField (curlTest (f n))
  have hF : Tendsto F atTop (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hconv he₀)
  have hJ : Tendsto J atTop (𝓝 j) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hj he₀)
  have hbn : (∫ x in U, ‖b x‖) = ∫ x, ‖b x‖ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hR] with x hx
    intro h
    have hx' : R+1 < ‖x‖ := by simpa [U,mem_closedBall,dist_zero_right] using h
    rw [hx (by linarith),norm_zero]
  have hL n : (∫ x, ‖f n x‖) ≤ (∫ x, ‖b x‖)+V*ε n := by
    have hfn : (∫ x in U, ‖f n x‖) = ∫ x, ‖f n x‖ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx; rw [hsup n x (by simpa [U,mem_closedBall,dist_zero_right] using hx),norm_zero]
    have hfI : (fun x => ‖f n x‖) =ᵐ[volume] (fun x => ‖F n x‖) := (testField_eq_ae _).symm.mono (fun _ hx => congrArg norm hx)
    rw [←hfn,←hbn,integral_congr_ae (ae_restrict_of_ae hfI)]
    calc
      _ ≤ ∫ x in U, ‖b x‖+‖(F n-b) x‖ := by
        apply integral_mono_ae (hb _).1 ((hb _).1.add (hb _).1)
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (F n) b)] with x hx
        change ‖F n x‖ ≤ ‖b x‖+‖(F n-b) x‖
        rw [hx,Pi.sub_apply]
        simpa only [add_sub_cancel] using norm_add_le (b x) (F n x-b x)
      _ ≤ _ := by
        rw [integral_add (hb _).1 (hb _).1]
        exact add_le_add (le_refl _) ((hb _).2.trans (mul_le_mul_of_nonneg_left (hconv n) hV))
  have hpoint n : ‖F n‖^2 ≤ h*((∫ x, ‖b x‖)+V*ε n)+C*(‖J n‖^2)^3/h^4 := by
    have h₁ := hs (f n) (hd n) h hh
    change ‖testField (f n)‖^2 ≤ _+C*(‖testField (curlTest (f n))‖^2)^3/h^4
    simp only [testField_norm_sq,curlTest_apply]
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (hL n) hh.le) (le_refl _))
  have hl := (((he₀.const_mul V).const_add (∫ x, ‖b x‖)).const_mul h).add
    ((((hJ.norm.pow 2).pow 3).const_mul C).div_const (h^4))
  exact le_of_tendsto_of_tendsto' (hF.norm.pow 2) (by simpa using hl) hpoint

/-- The current term has an arbitrarily small coefficient. The cost is a
multiple of the square of the global first moment of the magnetic field. -/
theorem bounded_graph_curl_interpolation {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {G : Set (E 3)} {b j : Field}, CurlGraph G b j →
      ∀ R : ℝ, (∀ᵐ x ∂volume, R < ‖x‖ → b x = 0) →
        ‖b‖^2 ≤ ε*‖j‖^2+K*(∫ x, ‖b x‖)^2 := by
  obtain ⟨C,hC,htr⟩ := bounded_graph_curl_truncation
  let D := max 1 (2*C/ε^3)
  have hD : 1 ≤ D := le_max_left ..
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hcoeff : 2*C ≤ D^4*ε^3 := by
    have h₁ : 2*C ≤ D*ε^3 := (div_le_iff₀ (pow_pos he 3)).mp (le_max_right ..)
    have h₂ : 1 ≤ D^3 := one_le_pow₀ hD
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hp.le (pow_nonneg he.le 3))]
  refine ⟨(2*D)^2,sq_nonneg _,?_⟩
  intro G b j hg R hR
  let N := ∫ x, ‖b x‖
  have hN : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  by_cases hs : ‖b‖^2 ≤ ε*‖j‖^2
  · exact hs.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hlt := lt_of_not_ge hs
  have hb : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => by
    rw [←h] at hlt; nlinarith only [hlt,mul_nonneg he.le (sq_nonneg ‖j‖)])
  have hh := htr hg R hR (D*‖b‖) (mul_pos hp hb)
  have hy : C*(‖j‖^2)^3/(D*‖b‖)^4 ≤ ‖b‖^2/2 := by
    apply (div_le_iff₀ (pow_pos (mul_pos hp hb) 4)).mpr
    have h := pow_le_pow_left₀ (mul_nonneg he.le (sq_nonneg ‖j‖)) hlt.le 3
    nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 4),
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (sq_nonneg ‖j‖) 3)]
  have hl : ‖b‖ ≤ 2*D*N := (mul_le_mul_iff_left₀ hb).mp (show ‖b‖*‖b‖ ≤ (2*D*N)*‖b‖ by
    dsimp [N]; nlinarith only [hh,hy])
  have hb' := (sq_le_sq₀ hb.le (mul_nonneg (by positivity) hN)).mpr hl
  change ‖b‖^2 ≤ ε*‖j‖^2+(2*D)^2*N^2
  nlinarith only [hb',mul_nonneg he.le (sq_nonneg ‖j‖)]

end Cowling.Weak
