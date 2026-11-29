module

public import Cowling.ClassicalHessianCurrent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal Classical
namespace Cowling
open Weak

/-- On each fixed compact set, a single constant bounds the full second-order potential
by the conductor current, with at most linear growth in the exponent. The integral
includes both sides of every interface that meets the set. -/
theorem PhysicalData.poloidal_newton_second_order_power (d : PhysicalData) (geo : Geometry d.conductor)
    {K : Set (E 5)} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p t : ℝ}, 2 ≤ p → 0 ≤ t → d.TransmissionRegularity → d.InteriorExtensionsAgree →
      d.VacuumHarmonicity → MatchedSpatialExtensions 2 d.conductor5 (d.w t) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      IntegrableOn (fun x => poloidalPotentialJet (d.w t) x^p) K ∧
        (∫ x in K, poloidalPotentialJet (d.w t) x^p)^(1/p) ≤
          C*p*(∫ y in d.conductor5, |laplacian (d.wInterior t) y|^p)^(1/p) := by
  obtain ⟨B,hB,low⟩ := d.poloidal_newton_first_order_power geo hK
  obtain ⟨D,hD,high⟩ := poloidal_hessian_coordinate_power
  refine ⟨B+25*D,by linarith,?_⟩
  intro p t hp ht htr hm hv hwall hfar
  let w := d.w t
  let v := newtonFirstOrderSize w
  let q := ENNReal.ofReal p
  let μ := volume.restrict K
  let Z := (∫ y in d.conductor5, |laplacian (d.wInterior t) y|^p)^(1/p)
  let H (i j : Fin 5) := spatialPartial j (spatialPartial i w)
  let h (i j : Fin 5) (x : E 5) := |H i j x|
  let hsum (i : Fin 5) := ∑ j, h i j
  let J := poloidalPotentialJet w
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ q := by simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  have hZ : 0 ≤ Z := Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hcont : Continuous v := newton_first_order_size_continuous (htr t ht).1
  have hpos (x : E 5) : 0 ≤ v x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := volume)).ne
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hvm : MemLp v q μ := MemLp.of_bound hcont.aestronglyMeasurable M
    ((ae_restrict_mem hK.measurableSet).mono (fun x hx => hM x hx))
  have hl' := low (by linarith only [hp] : 1 < p) ht htr hm hv hwall hfar
  have hl : lpNorm v q μ ≤ B*Z := by
    rw [←toReal_eLpNorm,PDE.toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv hp0 hvm]
    simpa only [fun x => Real.norm_of_nonneg (hpos x)] using hl'
  have hmH i j : MemLp (H i j) q μ ∧ lpNorm (H i j) q μ ≤ D*p*Z :=
    high d geo hK.isBounded hp ht htr hm hv hwall hfar i j
  have hhm i j : MemLp (h i j) q μ := by simpa only [h,Real.norm_eq_abs] using (hmH i j).1.norm
  have hhb i j : lpNorm (h i j) q μ ≤ D*p*Z := by
    simpa only [h,←Real.norm_eq_abs,lpNorm_norm (hmH i j).1.aestronglyMeasurable] using (hmH i j).2
  have hrow i : MemLp (hsum i) q μ := memLp_finsetSum' _ (fun j _ => hhm i j)
  have hbrow i : lpNorm (hsum i) q μ ≤ 5*(D*p*Z) := by
    apply (lpNorm_sum_le (fun j _ => hhm i j) hp1).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hhb i j)
  have htot : MemLp (∑ i, hsum i) q μ := memLp_finsetSum' _ (fun i _ => hrow i)
  have hbtot : lpNorm (∑ i, hsum i) q μ ≤ 25*(D*p*Z) := by
    apply (lpNorm_sum_le (fun i _ => hrow i) hp1).trans
    calc _ ≤ ∑ _ : Fin 5, 5*(D*p*Z) := Finset.sum_le_sum (fun i _ => hbrow i)
         _ = _ := by simp; ring
  have hsplit : J = v+(∑ i, hsum i) := by ext x; simp [J,poloidalPotentialJet,v,newtonFirstOrderSize,hsum,h,H,Finset.sum_apply]
  have hJ : MemLp J q μ := hsplit ▸ hvm.add htot
  have intJ := hJ.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hJpos (x : E 5) : 0 ≤ J x := poloidal_potential_jet_nonneg _ x
  have finite : Integrable (fun x => J x^p) μ := by
    simpa only [q,ENNReal.toReal_ofReal hp0.le,fun x => Real.norm_of_nonneg (hJpos x)] using intJ
  refine ⟨finite,?_⟩
  have he : lpNorm J q μ = (∫ x in K, J x^p)^(1/p) := by
    rw [←toReal_eLpNorm,PDE.toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv hp0 hJ]
    simp only [fun x => Real.norm_of_nonneg (hJpos x),μ]
  change (∫ x in K, J x^p)^(1/p) ≤ _
  rw [←he,hsplit]
  apply (lpNorm_add_le hvm hp1).trans ((add_le_add hl hbtot).trans ?_)
  have hcoef : B+25*(D*p) ≤ (B+25*D)*p := by
    nlinarith only [mul_nonneg (zero_le_one.trans hB) (show 0 ≤ p-1 by linarith only [hp])]
  calc B*Z+25*(D*p*Z) = (B+25*(D*p))*Z := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hZ

end Cowling
