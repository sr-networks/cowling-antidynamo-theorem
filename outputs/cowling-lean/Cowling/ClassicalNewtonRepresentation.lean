module

public import Cowling.ClassicalNewtonPair
public import Cowling.ClassicalWallExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The translated inverse powers of orders below five are integrable
on every compact set, including compact sets containing their pole. -/
theorem newton_inverse_power_integrable {K : Set (E 5)} (hK : IsCompact K) (c : E 5) {m : ℕ} (hm : m < 5) :
    IntegrableOn (fun y : E 5 => (‖y-c‖^m)⁻¹) K volume := by
  let f (y : E 5) := (‖y‖^m)⁻¹
  have hm' : (m:ℝ) < Module.finrank ℝ (E 5) := by simpa only [finrank_euclideanSpace_fin,Nat.cast_lt] using hm
  have hl : LocallyIntegrable f volume := locallyIntegrable_of_norm_le_rpow (by simp) hm'
    (C := 1) (ae_of_all _ (fun y => by
      rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,one_mul]
      exact le_of_eq (Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)))))
    (show Measurable f from (continuous_norm.measurable.pow_const m).inv).aestronglyMeasurable
  let e := Homeomorph.addRight (-c)
  have hi := hl.integrableOn_isCompact (hK.image e.continuous)
  have mp : MeasurePreserving e volume volume := measurePreserving_add_right volume (-c)
  have h := (mp.integrableOn_image e.isClosedEmbedding.measurableEmbedding).1 hi
  change IntegrableOn (fun y : E 5 => f (y + -c)) K volume at h
  simpa only [f,←sub_eq_add_neg] using h

/-- As the inner scale shrinks and the outer scale grows, the compact
difference test converges pointwise to the Newton kernel. -/
theorem newton_difference_converges (c y : E 5) :
    let a (j : ℕ) := 1/((j:ℝ)+1)
    let b (j : ℕ) := (j:ℝ)+1
    Tendsto (fun j => newtonRegularization c (a j) y-newtonRegularization c (b j) y) atTop (𝓝 (newtonRawKernel (y-c))) := by
  intro a b
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpa (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hpb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have h₁ : Tendsto (fun j => newtonRegularization c (a j) y) atTop (𝓝 (newtonRawKernel (y-c))) := by
    by_cases hy : y = c
    · subst y
      apply tendsto_const_nhds.congr
      intro j
      rw [newton_regularization_value _ _ (hpa j)]
      simp [newtonRawKernel]
    · have hpos : 0 < ‖y-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      exact tendsto_const_nhds.congr' ((ha.eventually_le_const hpos).mono (fun n hn => (newton_regularization_outside c y (hpa n) hn).symm))
  have h₂ : Tendsto (fun j => newtonRegularization c (b j) y) atTop (𝓝 0) := by
    have hsm : Tendsto (fun j => a j • (y-c)) atTop (𝓝 (0:E 5)) := by simpa only [zero_smul] using ha.smul (tendsto_const_nhds (x := y-c))
    have hr := hsm.norm.eventually_lt_const (show ‖(0:E 5)‖ < (1/2:ℝ) by norm_num)
    apply tendsto_const_nhds.congr'
    filter_upwards [hr] with j hj
    rw [newton_regularization_value c y (hpb j),show (b j)⁻¹ = a j by dsimp [a,b]; rw [one_div]]
    have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1/2:ℝ))).2 hj.le
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hs]),zero_mul]
  simpa only [sub_zero] using h₁.sub h₂

/-- Every continuous, decaying solution of the whole-space source
identity with a continuous conductor source has the Newton integral
representation at every point, including the interface and the axis. -/
theorem bounded_source_newton_representation {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {w z : E 5 → ℝ} (hw : Continuous w) (hz : Continuous z)
    (hfar : Tendsto w (vacuumInfinity (closure G)ᶜ) (𝓝 0))
    (he : ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
      (∫ y, w y*laplacian p y) = ∫ y in G, z y*p y) (c : E 5) :
    IntegrableOn (fun y => z y*newtonRawKernel (y-c)) G volume ∧
      w c = (∫ y in G, z y*newtonRawKernel (y-c))/(15*volume.real (ball (0:E 5) 1)) := by
  let a (j : ℕ) := 1/((j:ℝ)+1)
  let b (j : ℕ) := (j:ℝ)+1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hb' (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  obtain ⟨M,hm⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hz.continuousOn
  have hzM (y : E 5) (hy : y ∈ G) : |z y| ≤ |M| := (hm y (subset_closure hy)).trans (le_abs_self M)
  let d (y : E 5) := (‖y-c‖^3)⁻¹
  have hd : IntegrableOn d G volume := (newton_inverse_power_integrable hb.isCompact_closure c (by decide : 3 < 5)).mono_set subset_closure
  have hd₀ (y : E 5) : 0 ≤ d y := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  have hmeas : Measurable (fun y => z y*newtonRawKernel (y-c)) :=
    hz.measurable.mul ((((continuous_id.sub continuous_const).norm.measurable.pow_const 3).inv).neg)
  have hraw : IntegrableOn (fun y => z y*newtonRawKernel (y-c)) G volume := (hd.const_mul |M|).mono'
    hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem ho.measurableSet (fun y hy => by
      rw [Real.norm_eq_abs,abs_mul,newtonRawKernel,abs_neg,abs_of_nonneg (hd₀ y)]
      exact mul_le_mul_of_nonneg_right (hzM y hy) (hd₀ y)))
  refine ⟨hraw,(eq_div_iff newton_shell_mass_pos.ne').mpr ?_⟩
  let F (j : ℕ) (y : E 5) := z y*(newtonRegularization c (a j) y-newtonRegularization c (b j) y)
  have hi := tendsto_integral_of_dominated_convergence (μ := volume.restrict G) (F := F) (f := fun y => z y*newtonRawKernel (y-c))
    (fun y => (2*|M|)*d y)
    (fun j => (hz.mul ((newton_regularization_smooth c (a j)).continuous.sub (newton_regularization_smooth c (b j)).continuous)).aestronglyMeasurable)
    (hd.const_mul (2*|M|)) (fun j => ae_restrict_of_forall_mem ho.measurableSet (fun y hy => by
      change ‖z y*(_-_)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul]
      have hk := (abs_sub (newtonRegularization c (a j) y) (newtonRegularization c (b j) y)).trans
        (add_le_add (newton_regularization_bound c y (ha j)) (newton_regularization_bound c y (hb' j)))
      calc _ ≤ |M| * (d y+d y) := mul_le_mul (hzM y hy) hk (abs_nonneg _) (abs_nonneg _)
           _ = _ := by ring))
    (ae_of_all _ (fun y => (newton_difference_converges c y).const_mul (z y)))
  rw [bounded_conductor_vacuum_infinity hb] at hfar
  have hlim := (newton_shell_pair_limits hw hfar c).congr (fun j => newton_difference_pair hw he c (ha j) (hb' j))
  exact tendsto_nhds_unique hlim hi

/-- One-sided second-order matching gives a continuous representative
of the conductor current source, equal to the physical Laplacian at
every interior point. -/
theorem PhysicalData.continuous_poloidal_source (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) {t : ℝ} (ht : 0 ≤ t)
    (hwall : MatchedSpatialExtensions 2 d.conductor5 (d.w t)) :
    ∃ Z : E 5 → ℝ, Continuous Z ∧ EqOn Z (laplacian (d.wInterior t)) d.conductor5 := by
  have hG := d.lifted_conductor_open_bounded geo
  have hside (x : E 5) (_ : x ∈ closure d.conductor5) : SmoothSideAt 2 (d.w t) (closure d.conductor5) x := by
    obtain ⟨U,hU,hx,f,_,hf,_,he,_⟩ := hwall x
    refine ⟨f,hf.contDiffAt (hU.mem_nhds hx),?_⟩
    have hn : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hc
    exact (he ⟨hy,hc⟩).symm
  obtain ⟨u,hu,he⟩ := compact_smooth_side_representative hG.2.isCompact_closure hside
  refine ⟨laplacian u,continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt hu.contDiffAt),?_⟩
  intro x hx
  have hp := he x (subset_closure hx)
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (hG.1.mem_nhds hx) subset_closure)] at hp
  exact cartesian_laplacian_congr_near (hp.trans (mem_of_superset (hG.1.mem_nhds hx) (fun y hy => (hm t ht y (subset_closure hy)).1.symm)))

/-- At every point of the lift the poloidal potential is the normalized
Newton integral of the actual current source over the conductor.
Transmission cancels every interface contribution to this representation. -/
theorem PhysicalData.poloidal_newton_representation (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 ≤ t) (hwall : MatchedSpatialExtensions 2 d.conductor5 (d.w t))
    (hfar : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)) (x : E 5) :
    let z := laplacian (d.wInterior t)
    IntegrableOn (fun y => z y*newtonRawKernel (y-x)) d.conductor5 volume ∧
      d.w t x = (∫ y in d.conductor5, z y*newtonRawKernel (y-x))/(15*volume.real (ball (0:E 5) 1)) := by
  intro z
  obtain ⟨Z,hZ,he⟩ := d.continuous_poloidal_source geo hm ht hwall
  have hG := d.lifted_conductor_open_bounded geo
  have H := bounded_source_newton_representation hG.1 hG.2 (htr t ht).1.continuous hZ hfar (fun p =>
    (d.distributional_poloidal_laplacian geo htr hm hv ht hwall p).2.trans (setIntegral_congr_fun hG.1.measurableSet
      (fun y hy => congrArg (· * p y) (he hy).symm))) x
  have hmatch : EqOn (fun y => Z y*newtonRawKernel (y-x)) (fun y => z y*newtonRawKernel (y-x)) d.conductor5 :=
    fun y hy => congrArg (· * newtonRawKernel (y-x)) (he hy)
  exact ⟨H.1.congr_fun hmatch hG.1.measurableSet,H.2.trans (congrArg (· / _) (setIntegral_congr_fun hG.1.measurableSet hmatch))⟩

end Cowling
