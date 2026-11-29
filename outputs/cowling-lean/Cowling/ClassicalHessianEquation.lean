module

public import Cowling.ClassicalSquareForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A locally Lipschitz scalar obeys the gradient form of Green's identity
for every smooth compactly supported scalar test, even across interfaces. -/
theorem lipschitz_gradient_laplacian_pair {n : ℕ} {v : E n → ℝ} (hv : LocallyLipschitz v)
    (p : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤) :
    Integrable (fun x => dot (gradient v x) (gradient p x)) ∧
      (∫ x, dot (gradient v x) (gradient p x)) = -(∫ x, v x*laplacian p x) := by
  let D (j : Fin n) := TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single j 1) p
  have eqD (j : Fin n) : (D j : E n → ℝ) = spatialPartial j p := newton_test_partial_coe p j
  have int (j : Fin n) : Integrable (fun x => spatialPartial j v x*spatialPartial j p x) := by
    simpa only [eqD] using (locally_lipschitz_partial_pair hv j (D j)).1
  have rhs (j : Fin n) : Integrable (fun x => v x*spatialPartial j (spatialPartial j p) x) := by
    let dd := TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single j 1) (D j)
    have he : (dd : E n → ℝ) = spatialPartial j (spatialPartial j p) := by rw [show (dd : E n → ℝ) = _ from newton_test_partial_coe (D j) j,eqD]
    simpa only [he,Pi.mul_def] using (hv.continuous.mul dd.continuous).integrable_of_hasCompactSupport (μ := volume) dd.hasCompactSupport.mul_left
  have pair (j : Fin n) : (∫ x, spatialPartial j v x*spatialPartial j p x) = -(∫ x, v x*spatialPartial j (spatialPartial j p) x) := by
    have h := (locally_lipschitz_partial_pair hv j (D j)).2
    rw [eqD] at h
    linarith only [h]
  change Integrable (fun x => ∑ j, spatialPartial j v x*spatialPartial j p x) ∧ _
  refine ⟨integrable_finsetSum _ (fun j _ => int j),?_⟩
  change (∫ x, ∑ j, spatialPartial j v x*spatialPartial j p x) = _
  simp only [laplacian,Finset.mul_sum,integral_finsetSum _ (fun j _ => int j),integral_finsetSum _ (fun j _ => rhs j),pair,Finset.sum_neg_distrib]

/-- Each row of the physical Hessian is the weak gradient of a square
integrable first derivative on all of space. Its divergence-form forcing
is the conductor current in that coordinate, extended by zero through all
vacuum components. No derivative of the conductor indicator is taken. -/
theorem PhysicalData.poloidal_hessian_weak_equation (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 ≤ t) (hwall : MatchedSpatialExtensions 2 d.conductor5 (d.w t))
    (hfar : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)) (i : Fin 5) :
    let u := spatialPartial i (d.w t)
    let z := laplacian (d.wInterior t)
    MemLp u 2 volume ∧ (∀ j, MemLp (spatialPartial j u) 2 volume) ∧
      ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
        (∀ j, (∫ x, u x*spatialPartial j p x) = -(∫ x, spatialPartial j u x*p x)) ∧
        Integrable (fun x => dot (gradient u x) (gradient p x)) ∧
          (∫ x, dot (gradient u x) (gradient p x)) = ∫ x in d.conductor5, z x*spatialPartial i p x := by
  intro u z
  have hG := d.lifted_conductor_open_bounded geo
  have hl := (matched_potential_partial hG.1 geo.liftedBoundary (htr t ht).1 hwall i).locallyLipschitz hG.1
  have hH := (d.poloidal_hessian_energy geo htr hm hv ht hwall hfar).1
  have eqn p := (d.distributional_poloidal_laplacian geo htr hm hv ht hwall p).2
  obtain ⟨Z,hZ,he⟩ := d.continuous_poloidal_source geo hm ht hwall
  have hs := bounded_source_newton_first_order_square_integrable hG.1 hG.2 (htr t ht).1 hZ hfar (fun p =>
    (eqn p).trans (setIntegral_congr_fun hG.1.measurableSet (fun y hy => congrArg (· * p y) (he hy).symm)))
  have h0 (x : E 5) : |u x| ≤ newtonFirstOrderSize (d.w t) x :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (spatialPartial j (d.w t) x)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨(memLp_two_iff_integrable_sq hl.continuous.aestronglyMeasurable).2 (hs.mono'
    (hl.continuous.pow 2).aestronglyMeasurable (ae_of_all _ (fun x => ?_))),fun j => ?_,fun p => ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (u x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0 x) 2
  · have mm : Measurable (spatialPartial j u) := measurable_fderiv_apply_const ℝ u _
    refine (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).2 (hH.mono' (mm.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun x => ?_)))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun k _ => sq_nonneg (spatialPartial j (spatialPartial k (d.w t)) x)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (spatialPartial k (spatialPartial l (d.w t)) x))) (Finset.mem_univ j))
  · have H := lipschitz_gradient_laplacian_pair hl p
    have eqj := newton_source_partial_pair (htr t ht).1 eqn i p
    exact ⟨fun j => (locally_lipschitz_partial_pair hl j p).2,H.1,H.2.trans ((congrArg Neg.neg eqj).trans (neg_neg _))⟩

end Cowling
