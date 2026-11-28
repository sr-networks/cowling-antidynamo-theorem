module

public import Cowling.WeakCoefficientStability

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- A single square-integrable envelope controls the squared error of the
physical electromotive fields evaluated on the reference field and current. -/
theorem spatial_emf_error_bound (v w f k : E 3) (η ζ V M : ℝ)
    (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) (hη : |η| ≤ M) (hζ : |ζ| ≤ M) :
    ‖(cross3 v f-η • k)-(cross3 w f-ζ • k)‖^2 ≤
      8*(V^2*‖f‖^2+M^2*‖k‖^2) := by
  have h (u : E 3) (d : ℝ) (hu : ‖u‖ ≤ V) (hd : |d| ≤ M) :
      ‖cross3 u f-d • k‖ ≤ V*‖f‖+M*‖k‖ := by
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add ((norm_cross3_le ..).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hh := (norm_sub_le ..).trans (add_le_add (h v η hv hη) (h w ζ hw hζ))
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hh)).mpr hh
  nlinarith only [hs,sq_nonneg (V*‖f‖-M*‖k‖)]

/-- Almost-everywhere coefficient convergence on conductor slices makes the
electromotive error vanish in spatial L² for almost every time. The dominating
bound uses only the reference field and current. -/
theorem coefficient_residual_convergence {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {c : ℕ → Coefficients} {d : Coefficients},
      (∀ n, Admissible G (c n) a M L) → Admissible G d a M L →
      (∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
        Tendsto (fun n => (c n).velocity r x) atTop (𝓝 (d.velocity r x)) ∧
        Tendsto (fun n => (c n).eta (r,x)) atTop (𝓝 (d.eta (r,x)))) →
      ∀ F K : ℝ → Field, ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)),
        let e := fun n => ‖conductorEmf G (c n) F K r-conductorEmf G d F K r‖^2
        (∀ n, e n ≤ 8*(V^2*‖F r‖^2+M^2*‖K r‖^2)) ∧ Tendsto e atTop (𝓝 0) := by
  obtain ⟨V,hV,hv⟩ := uniform_velocity_bound (η₀ := a) (η₁ := M) geo.isOpen.measurableSet geo.bounded hL
  refine ⟨V,hV,?_⟩
  intro c d hc hd hlim F K
  let hm := geo.isOpen.measurableSet
  have bound (b : Coefficients) (hb : Admissible G b a M L) :
      ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume, x ∈ G →
        ‖b.velocity r x‖ ≤ V ∧ |b.eta (r,x)| ≤ M := by
    filter_upwards [hv b hb,hb.2.2.2.2.2.2] with r ht he
    apply (ae_restrict_iff' hm).mp
    filter_upwards [ht,he] with x h₁ h₂
    exact ⟨h₁,(abs_of_pos (ha.trans_le h₂.1)).symm ▸ h₂.2.1⟩
  filter_upwards [ae_all_iff.mpr (fun n => bound (c n) (hc n)),bound d hd,hlim,
    ae_all_iff.mpr (fun n => conductorEmf_ae geo ha hL (hc n) F K),
    conductorEmf_ae geo ha hL hd F K] with r hbn hbd ht hcn hcd
  let e := fun n => conductorEmf G (c n) F K r-conductorEmf G d F K r
  let g := fun (n : ℕ) (x : E 3) => ‖e n x‖^2
  let H := fun x => 8*(V^2*‖F r x‖^2+M^2*‖K r x‖^2)
  have hi (b : Field) := (memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b)
  have hH : Integrable H := (((hi (F r)).const_mul (V^2)).add ((hi (K r)).const_mul (M^2))).const_mul 8
  have hH' : ∫ x, H x = 8*(V^2*‖F r‖^2+M^2*‖K r‖^2) := by
    simp only [H,integral_const_mul,integral_add ((hi (F r)).const_mul _) ((hi (K r)).const_mul _),field_energy_integral]
  have hrepr := ae_all_iff.mpr (fun n => Lp.coeFn_sub (conductorEmf G (c n) F K r) (conductorEmf G d F K r))
  have hpt : ∀ᵐ x ∂volume, (∀ n, g n x ≤ H x) ∧ Tendsto (fun n => g n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hbn,hbd,(ae_restrict_iff' hm).mp ht,
      ae_all_iff.mpr hcn,hcd,hrepr] with x hn hd' hx hrn hrd hsub
    have heq n : e n x = conductorEmfFun G (c n) F K r x-conductorEmfFun G d F K r x := by
      rw [show e n x = _ from hsub n,Pi.sub_apply,hrn n,hrd]
    by_cases hG : x ∈ G
    · simp only [conductorEmfFun,indicator_of_mem hG] at heq
      refine ⟨fun n => ?_,?_⟩
      · dsimp only [g]; rw [heq]
        exact spatial_emf_error_bound _ _ _ _ _ _ _ _ (hn n hG).1 (hd' hG).1 (hn n hG).2 (hd' hG).2
      · have hcont : Continuous (fun w : E 3 => cross3 w (F r x)) := by unfold cross3; fun_prop
        obtain ⟨hvel,hη⟩ := hx hG
        have h := (((hcont.tendsto _).comp hvel).sub (hη.smul (tendsto_const_nhds (x := K r x)))).sub_const
          (cross3 (d.velocity r x) (F r x)-d.eta (r,x) • K r x)
        simpa only [g,heq,Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using h.norm.pow 2
    · simp only [conductorEmfFun,indicator_of_notMem hG,sub_self] at heq
      simp only [g,heq,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact ⟨fun _ => by dsimp [H]; positivity,tendsto_const_nhds⟩
  have hg n : ∫ x, g n x = ‖e n‖^2 := field_energy_integral _
  constructor
  · intro n
    change ‖e n‖^2 ≤ _
    rw [←hg,←hH']
    exact integral_mono_ae (hi _) hH (hpt.mono (fun _ h => h.1 n))
  · have h := tendsto_integral_of_dominated_convergence H (fun n => (hi (e n)).aestronglyMeasurable) hH
      (fun n => hpt.mono (fun x h => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖e n x‖)]; exact h.1 n))
      (hpt.mono (fun _ h => h.2))
    simpa only [integral_zero,field_energy_integral] using h

/-- Uniformly bounded coefficients converging almost everywhere give uniform
convergence in magnetic energy on every finite time interval and strong L²
convergence of the currents. Both trajectories solve the original weak equation.
The envelope bounds every time in the interval with the same sequence. -/
theorem solution_coefficient_stability {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : ℕ → Coefficients} {d : Coefficients}
    (hc : ∀ n, Admissible G (c n) a M L) (hd : Admissible G d a M L)
    (hcoeff : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
      Tendsto (fun n => (c n).velocity r x) atTop (𝓝 (d.velocity r x)) ∧
      Tendsto (fun n => (c n).eta (r,x)) atTop (𝓝 (d.eta (r,x))))
    {B J : ℕ → ℝ → Field} {F K : ℝ → Field} (u : ∀ n, Solution G (c n) (B n) (J n))
    (v : Solution G d F K) (h₀ : Tendsto (fun n => B n 0) atTop (𝓝 (F 0))) {T : ℝ} (hT : 0 < T) :
    ∃ H : ℕ → ℝ, Tendsto H atTop (𝓝 0) ∧ ∀ n t, t ∈ Icc 0 T →
      ‖B n t-F t‖^2/2+a/4*(∫ r in Ioc 0 t, ‖J n r-K r‖^2) ≤ H n := by
  obtain ⟨Q,hQ,hpower⟩ := difference_power_bound geo ha hL (M := M)
  obtain ⟨V,_,hres⟩ := coefficient_residual_convergence geo ha hL (M := M)
  let X := fun n => powerExcess G (c n) d (B n) (J n) F K a Q
  let P := fun r => 8*(V^2*‖F r‖^2+M^2*‖K r‖^2)/a
  have hiX n : IntegrableOn (X n) (Ioc 0 T) := powerExcess_integrable geo ha hM hL (hc n) hd (u n) v Q hT
  have hP : IntegrableOn P (Ioc 0 T) := by
    have hF : IntegrableOn (fun r => ‖F r‖^2) (Icc 0 T) :=
      ((v.continuous.mono (fun _ h => h.1)).norm.pow 2).integrableOn_compact isCompact_Icc
    have hK := (memLp_two_iff_integrable_sq_norm (v.currentL2 T hT).aestronglyMeasurable).mp (v.currentL2 T hT)
    have hi : IntegrableOn P (Icc 0 T) := (((hF.const_mul (V^2)).add (hK.const_mul (M^2))).const_mul 8).div_const a
    exact hi.mono_set Ioc_subset_Icc_self
  have hμ := Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ h => h.1.le) (le_refl volume)
  have hz : ∀ᵐ r ∂volume.restrict (Ioc 0 T), (∀ n, ‖X n r‖ ≤ P r) ∧ Tendsto (fun n => X n r) atTop (𝓝 0) := by
    apply ae_mono hμ
    filter_upwards [ae_all_iff.mpr (fun n => hpower (hc n) hd (u n) v),hres hc hd hcoeff F K] with r hp hr
    let E := fun n => ‖conductorEmf G (c n) F K r-conductorEmf G d F K r‖^2
    have hlow n : 0 ≤ X n r := le_max_left ..
    have hhi n : X n r ≤ E n/a := max_le (by dsimp [E]; positivity) (by linarith only [hp n])
    refine ⟨fun n => ?_,squeeze_zero hlow hhi ?_⟩
    · rw [Real.norm_eq_abs,abs_of_nonneg (hlow n)]
      exact (hhi n).trans (div_le_div_of_nonneg_right (hr.1 n) ha.le)
    · simpa using hr.2.div_const a
  have hX := tendsto_integral_of_dominated_convergence P (fun n => (hiX n).aestronglyMeasurable) hP
    (fun n => hz.mono (fun _ h => h.1 n)) (hz.mono (fun _ h => h.2))
  have hX' : Tendsto (fun n => ∫ r in Ioc 0 T, X n r) atTop (𝓝 0) := by simpa using hX
  have he : Tendsto (fun n => ‖B n 0-F 0‖^2/2) atTop (𝓝 0) := by
    simpa using (((h₀.sub_const (F 0)).norm.pow 2).div_const 2)
  refine ⟨fun n => Real.exp (2*Q*T)*(‖B n 0-F 0‖^2/2+∫ r in Ioc 0 T, X n r),?_,?_⟩
  · simpa using (he.add hX').const_mul (Real.exp (2*Q*T))
  · exact fun n _ ht => solution_stability_budget geo ha hM hL hQ (hc n) hd (u n) v hT ht

/-- At every fixed time, the actual magnetic field converges strongly under a bounded
coefficient approximation with convergent initial data. -/
theorem solution_field_tendsto_of_coefficients {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : ℕ → Coefficients} {d : Coefficients}
    (hc : ∀ n, Admissible G (c n) a M L) (hd : Admissible G d a M L)
    (hcoeff : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
      Tendsto (fun n => (c n).velocity r x) atTop (𝓝 (d.velocity r x)) ∧
      Tendsto (fun n => (c n).eta (r,x)) atTop (𝓝 (d.eta (r,x))))
    {B J : ℕ → ℝ → Field} {F K : ℝ → Field} (u : ∀ n, Solution G (c n) (B n) (J n))
    (v : Solution G d F K) (h₀ : Tendsto (fun n => B n 0) atTop (𝓝 (F 0)))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => B n t) atTop (𝓝 (F t)) := by
  obtain ⟨H,hH,hbound⟩ := solution_coefficient_stability geo ha hM hL hc hd hcoeff u v h₀ (T := t+1) (by linarith)
  have hsq : Tendsto (fun n => ‖B n t-F t‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (g := fun n => 2*H n)
    · intro n
      have h := hbound n t ⟨ht,by linarith⟩
      have hi : 0 ≤ ∫ r in Ioc 0 t, ‖J n r-K r‖^2 := integral_nonneg (fun _ => sq_nonneg _)
      nlinarith only [h,mul_nonneg ha.le hi]
    · simpa using hH.const_mul 2
  have hn : Tendsto (fun n => ‖B n t-F t‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hsq)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

/-- A common decay estimate for a coefficient approximation passes to the
original solution with exactly the same prefactor and decay rate. -/
theorem decay_of_coefficient_approximation {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : ℕ → Coefficients} {d : Coefficients}
    (hc : ∀ n, Admissible G (c n) a M L) (hd : Admissible G d a M L)
    (hcoeff : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
      Tendsto (fun n => (c n).velocity r x) atTop (𝓝 (d.velocity r x)) ∧
      Tendsto (fun n => (c n).eta (r,x)) atTop (𝓝 (d.eta (r,x))))
    {B J : ℕ → ℝ → Field} {F K : ℝ → Field} (u : ∀ n, Solution G (c n) (B n) (J n))
    (v : Solution G d F K) (h₀ : Tendsto (fun n => B n 0) atTop (𝓝 (F 0)))
    {C σ : ℝ} (hdecay : ∀ n t, 0 ≤ t → ‖B n t‖^2 ≤ C*Real.exp (-σ*t)*‖B n 0‖^2)
    {t : ℝ} (ht : 0 ≤ t) : ‖F t‖^2 ≤ C*Real.exp (-σ*t)*‖F 0‖^2 := by
  have hb := solution_field_tendsto_of_coefficients geo ha hM hL hc hd hcoeff u v h₀ ht
  exact le_of_tendsto_of_tendsto' (hb.norm.pow 2) ((h₀.norm.pow 2).const_mul (C*Real.exp (-σ*t)))
    (fun n => hdecay n t ht)

end Cowling.Weak
