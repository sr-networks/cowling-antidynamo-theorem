module

public import Cowling.ClassicalParabolicPowerGain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling

/-- A joint first derivative makes the spatial slice gradient jointly
continuous. The statement also applies to the conductor-side extension at a wall. -/
theorem joint_spatial_gradient_continuousAt {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n}
    (h : ContDiffAt ℝ 1 W q) :
    ContinuousAt (fun m : ℝ × E n => gradient (fun y => W (m.1,y)) m.2) q := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let P (m : ℝ × E n) (i : Fin n) := spatialPartial i (fun y => W (m.1,y)) m.2
  have hP : ContinuousAt P q := by
    apply continuousAt_pi.mpr
    intro i
    have eq : (fun m => P m i) =ᶠ[𝓝 q] fun m => fderiv ℝ W m (0,EuclideanSpace.single i 1) :=
      (h.eventually (by decide)).mono (fun _ hm => space_slice_jet (hm.differentiableAt (by decide)) i)
    exact ((((h.fderiv_right (m := 0) (by decide)).continuousAt).clm_apply continuousAt_const).congr_of_eventuallyEq eq)
  exact e.continuous.continuousAt.comp hP

/-- Taking the correct roots of the integrated power gain gives the finite
exponent Moser estimate without raising its coefficient to the test power. -/
theorem moser_norm_gain_of_integral {G : Set (E 5)} (hb : Bornology.IsBounded G)
    {t r r' p C : ℝ} (hr' : 0 ≤ r') (hrr : r' ≤ r) (hr : r ≤ 1) (hp : 0 < p) (hC : 0 ≤ C)
    {R : ℝ × E 5 → ℝ} (hc : ContinuousOn R (Icc (t-1) t ×ˢ closure G)) (hn : ∀ x, 0 ≤ R x)
    (hi : (∫ s in (t-r')..t, ∫ x in G, (R (s,x))^(p*(7/5:ℝ))) ≤
      (C*(∫ s in (t-r)..t, ∫ x in G, (R (s,x))^p))^(7/5:ℝ)) :
    lpNorm R (ENNReal.ofReal (p*(7/5:ℝ))) (volume.restrict (moserCylinder G t r')) ≤
      C^(p⁻¹)*lpNorm R (ENNReal.ofReal p) (volume.restrict (moserCylinder G t r)) := by
  let A := ∫ s in (t-r)..t, ∫ x in G, (R (s,x))^p
  have hr₀ := hr'.trans hrr
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (sub_le_self t hr₀)
    (fun s _ => integral_nonneg (fun x => Real.rpow_nonneg (hn (s,x)) p))
  have hB := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hr')
    (fun s _ => integral_nonneg (μ := volume.restrict G) (fun x => Real.rpow_nonneg (hn (s,x)) (p*(7/5:ℝ))))
  have hp' : 0 < p*(7/5:ℝ) := mul_pos hp (by norm_num)
  have h := Real.rpow_le_rpow hB hi (one_div_nonneg.mpr hp'.le)
  rw [←Real.rpow_mul (mul_nonneg hC hA),show (7/5:ℝ)*(1/(p*(7/5)))=p⁻¹ by field_simp,
    Real.mul_rpow hC hA] at h
  rw [moser_cylinder_power hb hr' (hrr.trans hr) hp' hc hn,moser_cylinder_power hb hr₀ hr hp hc hn,one_div (a := p)]
  exact h

end Cowling
