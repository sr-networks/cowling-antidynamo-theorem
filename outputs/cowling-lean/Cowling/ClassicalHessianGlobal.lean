module

public import Cowling.ClassicalHessianProduct
public import Cowling.ClassicalNewtonFarEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The squared Hessian of a transmission potential integrates to the
squared Laplacian on all of space. Matching first derivatives permits
jumps in the one-sided Hessians on every wall. -/
theorem matched_global_hessian_energy {G : Set (E 5)} (ho : IsOpen G) (hb : SmoothBoundary G)
    {w : E 5 → ℝ} (hw : ContDiff ℝ 1 w) (hm : MatchedSpatialExtensions 2 G w)
    (h₁ : Integrable (fun x => newtonFirstOrderSize w x^2)) (h₂ : Integrable (fun x => (laplacian w x)^2)) :
    Integrable (hessianSquare w) ∧ (∫ x, hessianSquare w x) = ∫ x, (laplacian w x)^2 := by
  obtain ⟨χ,C,_,hχ,hone⟩ := hessian_exhaustion_cutoffs 5
  let F (m : ℕ) (x : E 5) := χ m x*w x
  have hE (m : ℕ) : Integrable (hessianSquare (F m)) ∧ Integrable (fun x => (laplacian (F m) x)^2) ∧
      (∫ x, hessianSquare (F m) x) = ∫ x, (laplacian (F m) x)^2 :=
    matched_cutoff_hessian_energy ho hb hw hm (hχ m).1 (hχ m).2.1
  have near (x : E 5) : ∀ᶠ m in atTop, F m =ᶠ[𝓝 x] w :=
    (hone x).mono (fun m h => h.mono (fun y hy => by change χ m y*w y = w y; rw [hy,one_mul]))
  have hL (x : E 5) : Tendsto (fun m => (laplacian (F m) x)^2) atTop (𝓝 ((laplacian w x)^2)) :=
    tendsto_const_nhds.congr' ((near x).mono (fun m h => congrArg (· ^ (2:ℕ)) (cartesian_laplacian_congr_near h).symm))
  have hH (x : E 5) : Tendsto (fun m => hessianSquare (F m) x) atTop (𝓝 (hessianSquare w x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [near x] with m h
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => congrArg (· ^ (2:ℕ))
      (cartesian_partial_congr_near (cartesian_partial_congr_near h j) i).eq_of_nhds.symm))
  have smooth := matched_spatial_smooth_ae ho hb hm
  have limL : Tendsto (fun m => ∫ x, (laplacian (F m) x)^2) atTop (𝓝 (∫ x, (laplacian w x)^2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 50*C^2*(newtonFirstOrderSize w x^2+(laplacian w x)^2))
      (fun m => (hE m).2.1.aestronglyMeasurable) ((h₁.add h₂).const_mul _) (fun m => ?_) (ae_of_all _ hL)
    filter_upwards [smooth] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hessian_cutoff_product_bounds hx (hχ m).1.contDiffAt ((hχ m).2.2 x)).1
  have limA : Tendsto (fun m => ∫⁻ x, ENNReal.ofReal (hessianSquare (F m) x)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, (laplacian w x)^2))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp limL).congr (fun m => ?_)
    change ENNReal.ofReal (∫ x, (laplacian (F m) x)^2) = _
    rw [←(hE m).2.2,ofReal_integral_eq_lintegral_ofReal (hE m).1 (ae_of_all _ (hessian_square_nonneg _))]
  have fat : (∫⁻ x, ENNReal.ofReal (hessianSquare w x)) ≤ ENNReal.ofReal (∫ x, (laplacian w x)^2) := by
    calc _ = ∫⁻ x, liminf (fun m => ENNReal.ofReal (hessianSquare (F m) x)) atTop :=
          lintegral_congr (fun x => (((ENNReal.continuous_ofReal.tendsto _).comp (hH x)).liminf_eq).symm)
         _ ≤ _ := (lintegral_liminf_le (fun m => (hessian_square_measurable (F m)).ennreal_ofReal)).trans_eq limA.liminf_eq
  have hint : Integrable (hessianSquare w) := ⟨(hessian_square_measurable _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hessian_square_nonneg _))).mpr (lt_of_le_of_lt fat ENNReal.ofReal_lt_top)⟩
  refine ⟨hint,?_⟩
  have limH : Tendsto (fun m => ∫ x, hessianSquare (F m) x) atTop (𝓝 (∫ x, hessianSquare w x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 800*C^2*(newtonFirstOrderSize w x^2+hessianSquare w x))
      (fun m => (hE m).1.aestronglyMeasurable) ((h₁.add hint).const_mul _) (fun m => ?_) (ae_of_all _ hH)
    filter_upwards [smooth] with x hx
    rw [Real.norm_of_nonneg (hessian_square_nonneg _ _)]
    exact (hessian_cutoff_product_bounds hx (hχ m).1.contDiffAt ((hχ m).2.2 x)).2
  exact tendsto_nhds_unique (limH.congr (fun m => (hE m).2.2)) limL

/-- For the physical lifted potential the total squared Hessian on the
conductor, every cavity and the exterior equals the integral of the
squared poloidal source on the conductor alone. -/
theorem PhysicalData.poloidal_hessian_energy (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 ≤ t) (hwall : MatchedSpatialExtensions 2 d.conductor5 (d.w t))
    (hfar : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)) :
    Integrable (hessianSquare (d.w t)) ∧ IntegrableOn (fun y => (laplacian (d.wInterior t) y)^2) d.conductor5 ∧
    (∫ x, hessianSquare (d.w t) x) = ∫ y in d.conductor5, (laplacian (d.wInterior t) y)^2 := by
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨Z,hZ,hmatch⟩ := d.continuous_poloidal_source geo hm ht hwall
  have h₁ := bounded_source_newton_first_order_square_integrable hG.1 hG.2 (htr t ht).1 hZ hfar (fun q =>
    (d.distributional_poloidal_laplacian geo htr hm hv ht hwall q).2.trans (setIntegral_congr_fun hG.1.measurableSet
      (fun y hy => congrArg (· * q y) (hmatch hy).symm)))
  let z := laplacian (d.wInterior t)
  have hI : IntegrableOn (fun y => z y^2) d.conductor5 :=
    (((hZ.pow 2).continuousOn.integrableOn_compact hG.2.isCompact_closure).mono_set subset_closure).congr_fun
      (fun y hy => congrArg (· ^ (2:ℕ)) (hmatch hy)) hG.1.measurableSet
  have hz : (fun x => (laplacian (d.w t) x)^2) =ᵐ[volume] d.conductor5.indicator (fun y => z y^2) := by
    have hn : ∀ᵐ x ∂volume, x ∉ frontier d.conductor5 := by
      simpa [ae_iff] using smoothBoundary_volume_zero hG.1 geo.liftedBoundary
    filter_upwards [hn] with x hx
    by_cases hc : x ∈ d.conductor5
    · have hg : d.wInterior t =ᶠ[𝓝 x] d.w t := mem_of_superset (hG.1.mem_nhds hc) (fun y hy => (hm t ht y (subset_closure hy)).1)
      rw [indicator_of_mem hc]
      exact congrArg (· ^ (2:ℕ)) (cartesian_laplacian_congr_near hg).symm
    · have he : x ∉ closure d.conductor5 := fun h => hx (hG.1.frontier_eq.symm ▸ ⟨h,hc⟩)
      simp [hc,hv t ht x he]
  have h₂ := ((integrable_indicator_iff hG.1.measurableSet).mpr hI).congr hz.symm
  obtain ⟨hH,H⟩ := matched_global_hessian_energy hG.1 geo.liftedBoundary (htr t ht).1 hwall h₁ h₂
  exact ⟨hH,hI,H.trans ((integral_congr_ae hz).trans (integral_indicator hG.1.measurableSet))⟩

end Cowling
