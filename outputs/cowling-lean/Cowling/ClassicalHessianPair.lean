module

public import Cowling.ClassicalNewtonLowerEstimate
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal Classical
namespace Cowling

/-- Every Cartesian derivative of a compactly supported Lipschitz function
belongs to all power spaces, including the endpoints. -/
theorem compact_lipschitz_partial_memLp {n : ℕ} {f : E n → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hs : HasCompactSupport f) (i : Fin n) (p : ENNReal) :
    MemLp (spatialPartial i f) p volume := by
  let e := EuclideanSpace.single i (1:ℝ)
  exact (hs.fderiv_apply ℝ e).memLp_of_bound (measurable_fderiv_apply_const ℝ f e).aestronglyMeasurable K
    (ae_of_all _ (fun x => by
      simpa [e] using ((fderiv ℝ f x).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg e))))

/-- Integration by parts for two Lipschitz functions uses their almost
everywhere Cartesian derivatives. The first factor has compact support. -/
theorem compact_lipschitz_partial_ibp {n : ℕ} {u v : E n → ℝ} {A B : ℝ≥0}
    (hu : LipschitzWith A u) (hv : LipschitzWith B v) (hs : HasCompactSupport u) (j : Fin n) :
    (∫ x, u x*spatialPartial j v x) = -(∫ x, v x*spatialPartial j u x) := by
  let e := EuclideanSpace.single j (1:ℝ)
  have h := hv.integral_lineDeriv_mul_eq (μ := volume) hu hs e
  have a : (∫ x, lineDeriv ℝ v x e*u x) = ∫ x, u x*spatialPartial j v x := by
    apply integral_congr_ae
    filter_upwards [hv.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv]; exact mul_comm ..
  have b : (∫ x, lineDeriv ℝ u x (-e)*v x) = -(∫ x, v x*spatialPartial j u x) := by
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [hu.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv,map_neg,neg_mul]
    exact congrArg Neg.neg (mul_comm ..)
  exact a.symm.trans (h.trans b)

/-- Two first derivatives can exchange coordinate directions inside their
whole-space product integral. Translating a compact Lipschitz factor before
integration by parts and then taking a difference quotient works even when
the derivatives have one-sided jumps at an interface. -/
theorem compact_lipschitz_mixed_pair {n : ℕ} {u v : E n → ℝ} {A B : ℝ≥0}
    (hu : LipschitzWith A u) (hv : LipschitzWith B v) (hs : HasCompactSupport u)
    (ht : HasCompactSupport v) (i j : Fin n) :
    (∫ x, spatialPartial i u x*spatialPartial j v x) = ∫ x, spatialPartial i v x*spatialPartial j u x := by
  let e := EuclideanSpace.single i (1:ℝ)
  have tr {f : E n → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (a : E n) :
      LipschitzWith C (fun x => f (x+a)) := LipschitzWith.of_dist_le_mul (fun x y => by
    simpa only [dist_add_right] using hf.dist_le_mul (x+a) (y+a))
  have shift (a : E n) : (∫ x, u (x+a)*spatialPartial j v x) = -(∫ x, v (x-a)*spatialPartial j u x) := by
    have s := compact_lipschitz_partial_ibp (tr hu a) hv (hs.comp_homeomorph (Homeomorph.addRight a)) j
    have eqn (x : E n) : spatialPartial j (fun y => u (y+a)) x = spatialPartial j u (x+a) := by
      unfold spatialPartial; rw [fderiv_comp_add_right]
    simp only [eqn] at s
    have h := integral_add_right_eq_self (μ := volume) (fun x => v (x-a)*spatialPartial j u x) a
    simp only [add_sub_cancel_right] at h
    exact s.trans (congrArg Neg.neg h)
  have ui := compact_lipschitz_partial_memLp hu hs j
  have vi := compact_lipschitz_partial_memLp hv ht j
  have prod {f g : E n → ℝ} (h : Continuous f) (k : HasCompactSupport f) (m : MemLp g ⊤ volume) (a : E n) :
      Integrable (fun x => f (x+a)*g x) := by
    exact ((h.comp (continuous_add_const a)).integrable_of_hasCompactSupport
      (k.comp_homeomorph (Homeomorph.addRight a))).mul_of_top_left m
  have hu0 : Integrable (fun x => u x*spatialPartial j v x) := (hu.continuous.integrable_of_hasCompactSupport (μ := volume) hs).mul_of_top_left (vi ⊤)
  have hv0 : Integrable (fun x => v x*spatialPartial j u x) := (hv.continuous.integrable_of_hasCompactSupport (μ := volume) ht).mul_of_top_left (ui ⊤)
  have Q (t : ℝ) :
      (∫ x, (t⁻¹ • (u (x+t • e)-u x))*spatialPartial j v x) =
      -(∫ x, (t⁻¹ • (v (x+t • (-e))-v x))*spatialPartial j u x) := by
    simp only [smul_eq_mul,mul_assoc,sub_mul,integral_const_mul]
    rw [integral_sub (prod hu.continuous hs (vi ⊤) (t • e)) hu0,integral_sub (prod hv.continuous ht (ui ⊤) (t • (-e))) hv0,
      shift,compact_lipschitz_partial_ibp hu hv hs j,smul_neg]
    simp only [sub_eq_add_neg]
    ring
  have h₁ := hu.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (memLp_one_iff_integrable.mp (vi 1)) e
  have h₂ := hv.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (memLp_one_iff_integrable.mp (ui 1)) (-e)
  have h := tendsto_nhds_unique (h₁.congr (fun t => Q t)) h₂.neg
  have hi : (∫ x, lineDeriv ℝ u x e*spatialPartial j v x) = ∫ x, spatialPartial i u x*spatialPartial j v x :=
    integral_congr_ae (hu.ae_differentiableAt.mono (fun x hx => congrArg (· * spatialPartial j v x) hx.lineDeriv_eq_fderiv))
  have hj : (∫ x, lineDeriv ℝ v x (-e)*spatialPartial j u x) = -(∫ x, spatialPartial i v x*spatialPartial j u x) := by
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [hv.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv,map_neg,neg_mul]; rfl
  rwa [hi,hj,neg_neg] at h

end Cowling
