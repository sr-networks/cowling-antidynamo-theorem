module

public import Cowling.WeakMeridianTrace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- A disk fourth-moment bound gives square-root vanishing of the stream
potential at the axis, with a constant uniform over the disk and the height. -/
theorem stream_bound_of_fourth_moment {d : ℝ × ℝ → ℝ} (hd : Continuous d) {r z A D : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 ≤ D)
    (hm : (∫ s in Ioc 0 r, s*d (s,z)^4) ≤ D*A^4) :
    |streamPotential d (r,z)| ≤ (1+D)*A*Real.sqrt r := by
  let v := fun s : ℝ => d (s,z)
  let H := A/Real.sqrt r
  have hH : 0 < H := div_pos hA (Real.sqrt_pos.mpr hr)
  have hv : Continuous v := hd.comp (continuous_id.prodMk continuous_const)
  have hpoint (s : ℝ) : |v s| ≤ H+v s^4/H^3 := by
    by_cases h : |v s| ≤ H
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (by positivity) (by positivity)))
    · have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le (le_of_not_ge h) 3) (abs_nonneg (v s))
      have hh : |v s| ≤ v s^4/H^3 := by
        apply (le_div_iff₀ (pow_pos hH 3)).mpr
        rw [mul_comm,← show |v s|^4 = v s^4 by exact Even.pow_abs (by decide : Even 4) _]
        nlinarith only [hc]
      exact hh.trans (le_add_of_nonneg_left hH.le)
  have hprim := stream_flux_primitive d (r,z)
  change r*streamPotential d (r,z) = ∫ s in 0..r, s*v s at hprim
  rw [intervalIntegral.integral_of_le hr.le] at hprim
  have hbound : r*|streamPotential d (r,z)| ≤ (r^2/2)*H+(D*A^4)/H^3 := by
    calc
      r*|streamPotential d (r,z)| = |∫ s in Ioc 0 r, s*v s| := by rw [←hprim,abs_mul,abs_of_pos hr]
      _ ≤ ∫ s in Ioc 0 r, |s*v s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioc 0 r, s*H+(s*v s^4)/H^3 := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
        · exact (continuous_id.mul hv).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact ((continuous_id.mul continuous_const).add ((continuous_id.mul (hv.pow 4)).div_const _)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · intro s hs
          rw [abs_mul,abs_of_pos hs.1]
          exact (mul_le_mul_of_nonneg_left (hpoint s) hs.1.le).trans_eq (by ring)
      _ ≤ _ := by
        have h₁ : IntegrableOn (fun s : ℝ => s*H) (Ioc 0 r) volume :=
          (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have h₂ : IntegrableOn (fun s : ℝ => (s*v s^4)/H^3) (Ioc 0 r) volume :=
          ((continuous_id.mul (hv.pow 4)).div_const _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [integral_add h₁ h₂,integral_mul_const,←intervalIntegral.integral_of_le hr.le,integral_id,integral_div]
        simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hm (pow_nonneg hH.le 3))
  have hval : (r^2/2)*H+(D*A^4)/H^3 = r*((1/2+D)*A*Real.sqrt r) := by
    dsimp [H]
    set t := Real.sqrt r
    have ht : 0 < t := Real.sqrt_pos.mpr hr
    rw [show r = t^2 from (Real.sq_sqrt hr.le).symm]
    field_simp [ht.ne',hA.ne']
  rw [hval] at hbound
  exact (le_of_mul_le_mul_left hbound hr).trans (by gcongr; linarith)

/-- The axial component of the localized field has a controlled sixth moment. -/
theorem axial_sixth_moment (X : Test (E 3)) :
    (∫ x, (coordTest X 2 x)^6) ≤ ∫ x, ‖X x‖^6 := by
  let q := coordTest X 2
  have hq : Continuous (fun x => q x^6) := q.continuous.pow 6
  have hX : Continuous (fun x => ‖X x‖^6) := X.continuous.norm.pow 6
  refine integral_mono (hq.integrable_of_hasCompactSupport (q.hasCompactSupport.comp_left
    (g := fun a : ℝ => a^6) (by norm_num))) (hX.integrable_of_hasCompactSupport
    (X.hasCompactSupport.norm.comp_left (g := fun a : ℝ => a^6) (by norm_num))) ?_
  intro x
  change (X x 2)^6 ≤ ‖X x‖^6
  rw [←Even.pow_abs (by decide : Even 6)]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (X x) 2) _

/-- Every smooth axisymmetric globally solenoidal field with finite field and
curl energy has a uniform square-root bound for its flux potential on a fixed
ball. This estimate uses the full physical energy on both sides of every wall. -/
theorem smooth_local_stream_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E 3 → E 3}, ContDiff ℝ ∞ f → (∀ θ x, f (rotate θ x) = rotate θ (f x)) →
      (∀ x, divergence f x = 0) → MemLp f 2 volume → MemLp (curl3 f) 2 volume →
      ∀ {A : ℝ}, 0 < A → (∫ x, ‖f x‖^2) ≤ A^2 → (∫ x, ‖curl3 f x‖^2) ≤ A^2 →
      ∀ p : ℝ × ℝ, 0 < p.1 → p.1^2+p.2^2 ≤ R^2 →
        |streamPotential (fun y => f (meridianLine y) 2) p| ≤ C*A*Real.sqrt p.1 := by
  obtain ⟨χ,L,hL,hχ,hball,hrot,hgrad⟩ := radial_field_cutoff R hR
  obtain ⟨S,hS,hSob⟩ := smooth_test_sobolev
  let K := 3*L^2+2
  let D := S*K^3+K
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1+D,by positivity,?_⟩
  intro f hf hr hd hf₂ hj₂ A hA hE hJ p hp hpR
  let X := cutoffTest χ hf
  let q := coordTest X 2
  let d := fun y => q (meridianLine y)
  have he := cutoffTest_energy χ (fun x => (abs_of_nonneg (hχ x).1).symm ▸ (hχ x).2) hgrad hf hd hf₂ hj₂
  have hloc : (∫ x, ‖curl3 X x‖^2)+(∫ x, (divergence X x)^2) ≤ K*A^2 := by
    apply he.trans
    calc
      _ ≤ 3*L^2*A^2+2*A^2 := by gcongr
      _ = _ := by dsimp [K]; ring
  have hloc₀ : 0 ≤ (∫ x, ‖curl3 X x‖^2)+(∫ x, (divergence X x)^2) :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  have h6 : (∫ x, q x^6) ≤ S*K^3*A^6 := by
    apply (axial_sixth_moment X).trans ((hSob X).trans _)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hloc₀ hloc 3) hS).trans_eq (by ring)
  have h2 : (∫ x, (spatialPartial 2 q x)^2) ≤ K*A^2 := (vertical_derivative_energy X).trans hloc
  have hsym θ x : q (rotate θ x) = q x := by
    change χ (rotate θ x)*f (rotate θ x) 2 = χ x*f x 2
    rw [hrot,hr]; rfl
  have htrace := meridian_disk_fourth_trace q hsym hA p.1 p.2
  let I := ∫ s in Ioc 0 p.1, s*d (s,p.2)^4
  have hi : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc (fun s hs => mul_nonneg hs.1.le (by positivity))
  have hf₄ : I ≤ D*A^4 := by
    have h₁ := div_le_div_of_nonneg_right h6 (sq_nonneg A)
    have h₂ := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
    have hs : S*K^3*A^6/A^2 = S*K^3*A^4 := by field_simp [hA.ne']
    rw [hs] at h₁
    change 2*Real.pi*I ≤ _ at htrace
    dsimp [D]
    nlinarith only [htrace,h₁,h₂,mul_nonneg (sub_nonneg.mpr Real.two_le_pi) hi,hi]
  have hm : Continuous meridianLine := by unfold meridianLine; fun_prop
  have hbound := stream_bound_of_fourth_moment (q.continuous.comp hm) hp hA hD hf₄
  have hsame : streamPotential (fun y => f (meridianLine y) 2) p = streamPotential d p := by
    apply mul_left_cancel₀ hp.ne'
    rw [stream_flux_primitive,stream_flux_primitive]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hp.le] at hs
    have hnorm : ‖meridianLine (s,p.2)‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
      rw [norm3_sq,meridianLine_coords]
      simpa using (add_le_add ((sq_le_sq₀ hs.1 hp.le).mpr hs.2) (le_refl (p.2^2))).trans hpR
    change s*f _ 2 = s*(χ (meridianLine (s,p.2))*f _ 2)
    rw [hball _ hnorm,one_mul]
  rwa [hsame]

end Cowling.Weak
