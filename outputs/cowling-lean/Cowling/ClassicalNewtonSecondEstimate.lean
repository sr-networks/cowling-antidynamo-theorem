module

public import Cowling.ClassicalHessianGlobal
public import Cowling.ClassicalWallPotentialEstimate
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The square of the sum of the twenty-five absolute Hessian entries
is bounded by twenty-five times the squared Frobenius norm. -/
theorem poloidal_jet_square_bound (w : E 5 → ℝ) (x : E 5) :
    poloidalPotentialJet w x^2 ≤ 2*newtonFirstOrderSize w x^2+50*hessianSquare w x := by
  let H (j i : Fin 5) := |spatialPartial i (spatialPartial j w) x|
  have five (u : Fin 5 → ℝ) : (∑ i, u i)^2 ≤ 5*∑ i, u i^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := u))
  have h : (∑ j, ∑ i, H j i)^2 ≤ 25*hessianSquare w x := by
    calc _ ≤ 5*∑ j, (∑ i, H j i)^2 := five _
         _ ≤ 5*∑ j, 5*∑ i, H j i^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => five (H j))) (by norm_num)
         _ = _ := by simp only [←Finset.mul_sum,H,sq_abs,hessianSquare]; rw [Finset.sum_comm]; ring
  change (newtonFirstOrderSize w x+(∑ j, ∑ i, H j i))^2 ≤ _
  nlinarith only [h,sq_nonneg (newtonFirstOrderSize w x-(∑ j, ∑ i, H j i))]

/-- The local second-order potential estimate at exponent two uses the
actual conductor current. The same constant works at every solution time
and the compact region may intersect any number of interfaces. -/
theorem PhysicalData.poloidal_newton_second_order_square (d : PhysicalData) (geo : Geometry d.conductor)
    {K : Set (E 5)} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t → d.TransmissionRegularity → d.InteriorExtensionsAgree →
      d.VacuumHarmonicity → MatchedSpatialExtensions 2 d.conductor5 (d.w t) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      IntegrableOn (fun x => poloidalPotentialJet (d.w t) x^2) K ∧
        (∫ x in K, poloidalPotentialJet (d.w t) x^2) ≤ C*(∫ x in d.conductor5, (laplacian (d.wInterior t) x)^2) := by
  obtain ⟨D,hD,est⟩ := d.poloidal_newton_first_order_power geo hK
  refine ⟨2*D^2+50,by nlinarith only [sq_nonneg D],?_⟩
  intro t ht htr hm hv hwall hfar
  let w := d.w t
  let z := laplacian (d.wInterior t)
  obtain ⟨hH,_,hE⟩ := d.poloidal_hessian_energy geo htr hm hv ht hwall hfar
  have hs : Continuous (newtonFirstOrderSize w) := newton_first_order_size_continuous (htr t ht).1
  have hsI : IntegrableOn (fun x => newtonFirstOrderSize w x^2) K := (hs.pow 2).continuousOn.integrableOn_compact (μ := volume) hK
  have u := est (p := 2) (by norm_num) ht htr hm hv hwall hfar
  simp only [Real.rpow_two,sq_abs,←Real.sqrt_eq_rpow] at u
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at a
  have hHK : (∫ x in K, hessianSquare w x) ≤ ∫ x in d.conductor5, z x^2 :=
    (setIntegral_le_integral hH (ae_of_all _ (hessian_square_nonneg _))).trans_eq hE
  let M (x : E 5) := 2*newtonFirstOrderSize w x^2+50*hessianSquare w x
  have hi : IntegrableOn M K := (hsI.const_mul 2).add (hH.integrableOn.const_mul 50)
  have hP i j : Measurable (spatialPartial i (spatialPartial j w)) :=
    measurable_fderiv_apply_const ℝ _ (EuclideanSpace.single i 1)
  have hj : Measurable (poloidalPotentialJet w) := by
    change Measurable (fun x => newtonFirstOrderSize w x+∑ j, ∑ i, |spatialPartial i (spatialPartial j w) x|)
    exact hs.measurable.add (Finset.measurable_fun_sum _ (fun j _ => Finset.measurable_fun_sum _ (fun i _ => by
      simpa only [Real.norm_eq_abs] using (hP i j).norm)))
  have hJ : IntegrableOn (fun x => poloidalPotentialJet w x^2) K := hi.mono' (hj.pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact poloidal_jet_square_bound w x))
  refine ⟨hJ,(integral_mono hJ hi (poloidal_jet_square_bound w)).trans ?_⟩
  change (∫ x in K, 2*newtonFirstOrderSize w x^2+50*hessianSquare w x) ≤ _
  have hiH : IntegrableOn (fun x => 50*hessianSquare w x) K := hH.integrableOn.const_mul 50
  rw [integral_add (hsI.const_mul 2) hiH,integral_const_mul,integral_const_mul]
  change (∫ x in K, newtonFirstOrderSize w x^2) ≤ D^2*(∫ x in d.conductor5, z x^2) at a
  linarith only [a,hHK]

end Cowling
