module

public import Cowling.ClassicalNewtonGradientPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- For a continuous bounded conductor source the gradient of the
decaying potential is the absolutely convergent integral of the first
derivative of the Newton kernel at every evaluation point. -/
theorem bounded_source_newton_partial {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {w z : E 5 → ℝ} (hw : ContDiff ℝ 1 w) (hz : Continuous z)
    (hfar : Tendsto w (vacuumInfinity (closure G)ᶜ) (𝓝 0))
    (he : ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
      (∫ y, w y*laplacian p y) = ∫ y in G, z y*p y) (c : E 5) (i : Fin 5) :
    IntegrableOn (fun y => z y*newtonRawDerivative i (y-c)) G volume ∧
      spatialPartial i w c = -(∫ y in G, z y*newtonRawDerivative i (y-c))/(15*volume.real (ball (0:E 5) 1)) := by
  let a (j : ℕ) := 1/((j:ℝ)+1)
  let b (j : ℕ) := (j:ℝ)+1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hb' (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  obtain ⟨A,hA,hreg⟩ := newton_regularization_partial_bound i
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hz.continuousOn
  have hzM (y : E 5) (hy : y ∈ G) : |z y| ≤ |M| := (hM y (subset_closure hy)).trans (le_abs_self M)
  let d (y : E 5) := (‖y-c‖^4)⁻¹
  have hd : IntegrableOn d G volume := (newton_inverse_power_integrable hb.isCompact_closure c (by decide : 4 < 5)).mono_set subset_closure
  have hd₀ (y : E 5) : 0 ≤ d y := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  have hm : Measurable (fun y => z y*newtonRawDerivative i (y-c)) := by
    unfold newtonRawDerivative
    fun_prop
  have hraw : IntegrableOn (fun y => z y*newtonRawDerivative i (y-c)) G volume := (hd.const_mul (|M| * 3)).mono'
    hm.aestronglyMeasurable (ae_restrict_of_forall_mem ho.measurableSet (fun y hy => by
      rw [Real.norm_eq_abs,abs_mul,mul_assoc]
      exact mul_le_mul (hzM y hy) (newton_raw_derivative_bound i (y-c)) (abs_nonneg _) (abs_nonneg _)))
  refine ⟨hraw,(eq_div_iff newton_shell_mass_pos.ne').mpr ?_⟩
  let D (s : ℝ) := spatialPartial i (newtonRegularization c s)
  have hD (s : ℝ) : Continuous (D s) := ((newton_regularization_smooth c s).continuous_fderiv (by simp)).clm_apply continuous_const
  let F (j : ℕ) (y : E 5) := z y*(D (a j) y-D (b j) y)
  have hi := tendsto_integral_of_dominated_convergence (μ := volume.restrict G) (F := F) (f := fun y => z y*newtonRawDerivative i (y-c))
    (fun y => (2*|M| * A)*d y) (fun j => (hz.mul ((hD _).sub (hD _))).aestronglyMeasurable)
    (hd.const_mul (2*|M| * A)) (fun j => ae_restrict_of_forall_mem ho.measurableSet (fun y hy => by
      change ‖z y*(D _ y-D _ y)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul]
      have h := (abs_sub (D (a j) y) (D (b j) y)).trans (add_le_add (hreg c y (ha j)) (hreg c y (hb' j)))
      calc _ ≤ |M| * (A*d y+A*d y) := mul_le_mul (hzM y hy) h (abs_nonneg _) (abs_nonneg _)
           _ = _ := by ring))
    (ae_of_all _ (fun y => (newton_difference_partial_converges i c y).const_mul (z y)))
  have hg : Continuous (spatialPartial i w) := (hw.continuous_fderiv (by decide)).clm_apply continuous_const
  rw [bounded_conductor_vacuum_infinity hb] at hfar
  obtain ⟨B,_,hB⟩ := newton_decaying_potential_bounded hw.continuous hfar
  have hlim := (newton_contracting_shell hg c).sub (newton_expanding_gradient_shell hw hB c i)
  have hp (j : ℕ) : (∫ v, spatialPartial i w (c+a j • v)*newtonShellProfile ‖v‖)-
      (∫ v, spatialPartial i w (c+b j • v)*newtonShellProfile ‖v‖) = -(∫ y in G, F j y) := by
    let p := newtonDifferenceTest c (ha j) (hb' j)
    have h := (newton_difference_shell_integral hg c (ha j) (hb' j)).trans (newton_source_partial_pair hw he i p)
    have hp' (y : E 5) : spatialPartial i p y = D (a j) y-D (b j) y := by
      unfold spatialPartial D
      change fderiv ℝ (fun v => newtonRegularization c (a j) v-newtonRegularization c (b j) v) y _ = _
      rw [fderiv_fun_sub ((newton_regularization_smooth c _).differentiable (by simp) _) ((newton_regularization_smooth c _).differentiable (by simp) _),sub_apply]
      rfl
    exact h.trans (congrArg Neg.neg (setIntegral_congr_fun ho.measurableSet (fun y _ => congrArg (z y * ·) (hp' y))))
  simpa only [sub_zero] using tendsto_nhds_unique (hlim.congr hp) hi.neg

/-- The first spatial derivatives of the physical potential have the
same Newton representation on both sides of every interface and at
the axis. The kernel in this formula has an integrable pole of order four. -/
theorem PhysicalData.poloidal_newton_gradient (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 ≤ t) (hwall : MatchedSpatialExtensions 2 d.conductor5 (d.w t))
    (hfar : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)) (x : E 5) (i : Fin 5) :
    let z := laplacian (d.wInterior t)
    IntegrableOn (fun y => z y*newtonRawDerivative i (y-x)) d.conductor5 volume ∧
      spatialPartial i (d.w t) x = -(∫ y in d.conductor5, z y*newtonRawDerivative i (y-x))/(15*volume.real (ball (0:E 5) 1)) := by
  intro z
  obtain ⟨Z,hZ,he⟩ := d.continuous_poloidal_source geo hm ht hwall
  have hG := d.lifted_conductor_open_bounded geo
  have H := bounded_source_newton_partial hG.1 hG.2 (htr t ht).1 hZ hfar (fun p =>
    (d.distributional_poloidal_laplacian geo htr hm hv ht hwall p).2.trans (setIntegral_congr_fun hG.1.measurableSet
      (fun y hy => congrArg (· * p y) (he hy).symm))) x i
  have hmatch : EqOn (fun y => Z y*newtonRawDerivative i (y-x)) (fun y => z y*newtonRawDerivative i (y-x)) d.conductor5 :=
    fun y hy => congrArg (· * newtonRawDerivative i (y-x)) (he hy)
  exact ⟨H.1.congr_fun hmatch hG.1.measurableSet,H.2.trans (congrArg (fun r : ℝ => -r / _) (setIntegral_congr_fun hG.1.measurableSet hmatch))⟩

end Cowling
