module

public import Cowling.ClassicalPoloidalCurrentDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The mass of the Newton value and derivative kernels on a bounded
conductor stays bounded as their singular point moves through all of space. -/
theorem newton_uniform_kernel_mass {G : Set (E 5)} (hb : Bornology.IsBounded G) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : E 5, (∫ y in G, newtonLowerMajorant (y-x)) ≤ D := by
  let B := closedBall (0:E 5) 1
  let k := B.indicator newtonLowerMajorant
  have hi : Integrable k volume := (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr (by
    simpa only [sub_zero] using newton_lower_majorant_integrable (isCompact_closedBall (0:E 5) 1) 0)
  have hk (v) : 0 ≤ k v := indicator_nonneg (fun x _ => newton_lower_majorant_nonneg x) v
  let I := ∫ y, k y
  have hI : 0 ≤ I := integral_nonneg hk
  let V := volume.real G
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨1+I+4*V,by positivity,?_⟩
  have bound (v : E 5) : newtonLowerMajorant v ≤ k v+4 := by
    by_cases hv : v ∈ B
    · rw [show k v = newtonLowerMajorant v from indicator_of_mem hv _]
      linarith
    · have hr : 1 ≤ ‖v‖ := le_of_lt (lt_of_not_ge (by simpa [B,mem_closedBall,dist_zero_right] using hv))
      have h₃ := inv_le_one_of_one_le₀ (one_le_pow₀ hr (n := 3))
      have h₄ := inv_le_one_of_one_le₀ (one_le_pow₀ hr (n := 4))
      rw [show k v = 0 from indicator_of_notMem hv _,zero_add]
      unfold newtonLowerMajorant
      linarith
  intro x
  have hit : Integrable (fun y => k (y-x)) volume := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (measurePreserving_sub_right volume x))
  have hconst : IntegrableOn (fun _ : E 5 => (4:ℝ)) G := integrableOn_const hb.measure_lt_top.ne
  have hh := integral_mono ((newton_lower_majorant_integrable hb.isCompact_closure x).mono_set (subset_closure (s := G)))
    (hit.integrableOn.add hconst) (fun y => bound (y-x))
  change (∫ y in G, newtonLowerMajorant (y-x)) ≤ ∫ y in G, k (y-x)+4 at hh
  rw [integral_add hit.integrableOn hconst,setIntegral_const,smul_eq_mul] at hh
  have total : (∫ y, k (y-x)) = I := by
    simpa only [I,sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) k (-x)
  have mass := (setIntegral_le_integral (s := G) hit (ae_of_all _ fun y => hk (y-x))).trans_eq total
  linarith only [hh,mass]

/-- The radius multiplying a gradient in the physical magnetic field can
be absorbed into the same integrable Newton kernel, even in the unbounded vacuum. -/
theorem newton_weighted_derivative_bound {x y : E 5} {R : ℝ} (hR : 0 ≤ R) (hy : ‖y‖ ≤ R) (i : Fin 5) :
    (1+‖x‖)*|newtonRawDerivative i (y-x)| ≤ (4+R)*newtonLowerMajorant (y-x) := by
  let v := y-x
  have hx : ‖x‖ ≤ R+‖v‖ := by
    calc _ ≤ ‖y‖+‖x-y‖ := (norm_le_norm_sub_add x y).trans_eq (add_comm ..)
         _ ≤ R+‖v‖ := add_le_add hy (norm_sub_rev x y).le
  have hc : ‖v‖*(‖v‖^4)⁻¹ = (‖v‖^3)⁻¹ := by
    by_cases hz : v = 0
    · simp [hz]
    · have hn := (norm_pos_iff.mpr hz).ne'
      field_simp
  have h3 : 0 ≤ (‖v‖^3)⁻¹ := by positivity
  have h4 : 0 ≤ (‖v‖^4)⁻¹ := by positivity
  calc _ ≤ (1+(R+‖v‖))*(3*(‖v‖^4)⁻¹) := mul_le_mul (add_le_add le_rfl hx) (newton_raw_derivative_bound i v)
         (abs_nonneg _) (by positivity)
       _ = (1+R)*(3*(‖v‖^4)⁻¹)+3*(‖v‖^3)⁻¹ := by
         linear_combination 3*hc
       _ ≤ _ := by
         change _ ≤ (4+R)*((‖v‖^3)⁻¹+3*(‖v‖^4)⁻¹)
         nlinarith only [h3,h4,mul_nonneg hR h3]

/-- The Newton representations give uniform bounds for the potential and its
radius-weighted derivatives in the conductor, in the cavities, and at infinity.
The coefficient uses only the size of the fixed conductor. -/
theorem PhysicalData.poloidal_newton_uniform (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t m : ℝ}, 0 ≤ t → 0 ≤ m → MatchedSpatialExtensions 2 d.conductor5 (d.w t) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      (∀ y ∈ d.conductor5, |laplacian (d.wInterior t) y| ≤ m) → ∀ x : E 5,
        |d.w t x| ≤ C*m ∧ ∀ i : Fin 5, (1+‖x‖)*|spatialPartial i (d.w t) x| ≤ C*m := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨D,hD,mass⟩ := newton_uniform_kernel_mass hb
  obtain ⟨R,hR,hrad⟩ := hb.exists_pos_norm_le
  let N := 15*volume.real (ball (0:E 5) 1)
  have hN : 0 < N := newton_shell_mass_pos
  let C := (4+R)*D/N
  refine ⟨C,div_pos (mul_pos (by linarith) hD) hN,?_⟩
  intro t m ht hm₀ wall far hz x
  let z := laplacian (d.wInterior t)
  let f := fun y => newtonLowerMajorant (y-x)
  have hI : IntegrableOn f d.conductor5 := (newton_lower_majorant_integrable hb.isCompact_closure x).mono_set subset_closure
  have maj (c : ℝ) (hc : 0 ≤ c) (k : E 5 → ℝ) (hk : ∀ y ∈ d.conductor5, c*|k (y-x)| ≤ (4+R)*f y) :
      c*|∫ y in d.conductor5, z y*k (y-x)| ≤ (m*(4+R))*D := by
    have h := norm_integral_le_of_norm_le (f := fun y => c*(z y*k (y-x))) (hI.const_mul (m*(4+R)))
      (ae_restrict_of_forall_mem ho.measurableSet (fun y hy => by
        change ‖c*(z y*k (y-x))‖ ≤ (m*(4+R))*f y
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hc,abs_mul]
        calc _ = |z y| * (c*|k (y-x)|) := by ring
             _ ≤ m*((4+R)*f y) := mul_le_mul (hz y hy) (hk y hy) (mul_nonneg hc (abs_nonneg _)) hm₀
             _ = _ := (mul_assoc ..).symm))
    change ‖∫ y in d.conductor5, c*(z y*k (y-x))‖ ≤ ∫ y in d.conductor5, (m*(4+R))*f y at h
    rw [integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hc,integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mass x) (mul_nonneg hm₀ (by linarith)))
  constructor
  · have eq := (d.poloidal_newton_representation geo htr hm hv ht wall far x).2
    rw [eq,abs_div,abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    have h := maj 1 zero_le_one newtonRawKernel (fun y _ => by
      have h₁ : |newtonRawKernel (y-x)| ≤ f y := by
        simp only [newtonRawKernel,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (‖y-x‖^3)⁻¹),f,newtonLowerMajorant]
        exact le_add_of_nonneg_right (by positivity)
      exact (one_mul _).le.trans (h₁.trans (le_mul_of_one_le_left (newton_lower_majorant_nonneg _) (by linarith))))
    rw [one_mul] at h
    exact h.trans_eq (by dsimp only [C]; field_simp)
  · intro i
    have eq := (d.poloidal_newton_gradient geo htr hm hv ht wall far x i).2
    rw [eq,abs_div,abs_neg,abs_of_pos hN,←mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    exact (maj (1+‖x‖) (by positivity) (newtonRawDerivative i)
      (fun y hy => newton_weighted_derivative_bound hR.le (hrad y hy) i)).trans_eq (by dsimp only [C]; field_simp)

end Cowling
