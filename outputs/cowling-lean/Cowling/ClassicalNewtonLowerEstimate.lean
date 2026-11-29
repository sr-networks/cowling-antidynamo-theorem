module

public import Cowling.ClassicalNewtonPower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The order-three and order-four singularities together dominate
the value kernel and every coordinate derivative kernel. -/
def newtonLowerMajorant (v : E 5) : ℝ := (‖v‖^3)⁻¹+3*(‖v‖^4)⁻¹

theorem newton_lower_majorant_nonneg (v : E 5) : 0 ≤ newtonLowerMajorant v := by
  unfold newtonLowerMajorant
  positivity

theorem newton_lower_majorant_measurable : Measurable newtonLowerMajorant := by
  unfold newtonLowerMajorant
  fun_prop

theorem newton_lower_majorant_integrable {K : Set (E 5)} (hK : IsCompact K) (c : E 5) :
    IntegrableOn (fun y => newtonLowerMajorant (y-c)) K volume :=
  (newton_inverse_power_integrable hK c (by decide : 3 < 5)).add
    ((newton_inverse_power_integrable hK c (by decide : 4 < 5)).const_mul 3)

/-- The local first-order size is the sum of the absolute values of
the potential and its five spatial partial derivatives. -/
def newtonFirstOrderSize (w : E 5 → ℝ) (x : E 5) := |w x|+∑ i, |spatialPartial i w x|

theorem newton_first_order_size_continuous {w : E 5 → ℝ} (hw : ContDiff ℝ 1 w) : Continuous (newtonFirstOrderSize w) :=
  hw.continuous.abs.add (continuous_finsetSum _ (fun i _ =>
    (show Continuous (spatialPartial i w) from (hw.continuous_fderiv (by decide)).clm_apply continuous_const).abs))

/-- The Newton formulas bound the first-order size pointwise by a
single integral with an integrable kernel. -/
theorem newton_first_order_majorized {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {w Z : E 5 → ℝ} (hw : ContDiff ℝ 1 w) (hZ : Continuous Z)
    (hfar : Tendsto w (vacuumInfinity (closure G)ᶜ) (𝓝 0))
    (he : ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
      (∫ y, w y*laplacian p y) = ∫ y in G, Z y*p y) (x : E 5) :
    newtonFirstOrderSize w x ≤ (6/(15*volume.real (ball (0:E 5) 1)))*(∫ y in G, |Z y| * newtonLowerMajorant (y-x)) := by
  let N := 15*volume.real (ball (0:E 5) 1)
  let F (y : E 5) := |Z y| * newtonLowerMajorant (y-x)
  let A := ∫ y in G, F y
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hZ.continuousOn
  have hm : Measurable F := hZ.abs.measurable.mul (newton_lower_majorant_measurable.comp (measurable_id.sub measurable_const))
  have hI : IntegrableOn F G volume := (((newton_lower_majorant_integrable hb.isCompact_closure x).mono_set subset_closure).const_mul |B|).mono'
    hm.aestronglyMeasurable (ae_restrict_of_forall_mem ho.measurableSet (fun y hy => by
      change ‖|Z y| * newtonLowerMajorant (y-x)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (newton_lower_majorant_nonneg _))]
      exact mul_le_mul_of_nonneg_right ((hB y (subset_closure hy)).trans (le_abs_self B)) (newton_lower_majorant_nonneg _)))
  have major (K : E 5 → ℝ) (hK : ∀ y, |K y| ≤ newtonLowerMajorant y) : |∫ y in G, Z y*K (y-x)| ≤ A := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (f := fun y => Z y*K (y-x)) hI (ae_of_all _ (fun y => ?_))
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  have h0 : |w x| ≤ A/N := by
    rw [(bounded_source_newton_representation ho hb hw.continuous hZ hfar he x).2,abs_div,abs_of_pos newton_shell_mass_pos]
    exact div_le_div_of_nonneg_right (major newtonRawKernel (fun y => by
      rw [newtonRawKernel,abs_neg,abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (by positivity))) newton_shell_mass_pos.le
  have h1 (i : Fin 5) : |spatialPartial i w x| ≤ A/N := by
    rw [(bounded_source_newton_partial ho hb hw hZ hfar he x i).2,abs_div,abs_neg,abs_of_pos newton_shell_mass_pos]
    exact div_le_div_of_nonneg_right (major (newtonRawDerivative i) (fun y =>
      (newton_raw_derivative_bound i y).trans (le_add_of_nonneg_left (by positivity)))) newton_shell_mass_pos.le
  change |w x|+(∑ i, |spatialPartial i w x|) ≤ (6/N)*A
  calc _ ≤ A/N+∑ _ : Fin 5, A/N := add_le_add h0 (Finset.sum_le_sum (fun i _ => h1 i))
       _ = _ := by simp; ring

/-- On each fixed compact part of the lift one geometry-dependent
constant bounds the potential and its gradient by the conductor
current in every real power norm above one. -/
theorem bounded_source_newton_first_order_power {G K : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 1 < p → ∀ {w Z : E 5 → ℝ}, ContDiff ℝ 1 w → Continuous Z →
      Tendsto w (vacuumInfinity (closure G)ᶜ) (𝓝 0) →
      (∀ q : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
        (∫ y, w y*laplacian q y) = ∫ y in G, Z y*q y) →
      (∫ x in K, newtonFirstOrderSize w x^p)^(1/p) ≤ C*(∫ y in G, |Z y|^p)^(1/p) := by
  obtain ⟨r,_,hr⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨s,_,hs⟩ := hb.exists_pos_norm_le
  let S := closedBall (0:E 5) (r+s)
  let L := 6/(15*volume.real (ball (0:E 5) 1))
  have hL : 0 ≤ L := div_nonneg (by norm_num) newton_shell_mass_pos.le
  let k := S.indicator (fun v => L*newtonLowerMajorant v)
  have hmS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hk : Measurable k := (measurable_const.mul newton_lower_majorant_measurable).indicator hmS
  have hk₀ (y : E 5) : 0 ≤ k y := indicator_nonneg (fun v _ => mul_nonneg hL (newton_lower_majorant_nonneg v)) y
  have hi : Integrable k := (integrable_indicator_iff hmS).2 (by
    have h := (newton_lower_majorant_integrable (isCompact_closedBall (0:E 5) (r+s)) 0).const_mul L
    change Integrable (fun v => L*newtonLowerMajorant v) (volume.restrict (closedBall (0:E 5) (r+s)))
    simpa only [sub_zero] using h)
  refine ⟨max 1 (∫ v, k v),le_max_left ..,?_⟩
  intro p hp w Z hw hZ hfar he
  let u := G.indicator (fun y => |Z y|)
  have hu : Measurable u := hZ.abs.measurable.indicator ho.measurableSet
  have hu₀ (v : E 5) : 0 ≤ u v := indicator_nonneg (fun y _ => abs_nonneg (Z y)) v
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hZ.continuousOn
  have hbound (y : E 5) : u y ≤ |M| := by
    by_cases hy : y ∈ G
    · rw [show u y = |Z y| from indicator_of_mem hy _]
      exact (hM y (subset_closure hy)).trans (le_abs_self _)
    · rw [show u y = 0 from indicator_of_notMem hy _]
      exact abs_nonneg _
  have hp₀ := zero_lt_one.trans hp
  have hup : (fun y => u y^p) = G.indicator (fun y => |Z y|^p) := by
    funext y
    by_cases h : y ∈ G
    · simp [u,h]
    · simp [u,h,Real.zero_rpow hp₀.ne']
  have hiu : Integrable (fun y => u y^p) := by
    rw [hup,integrable_indicator_iff ho.measurableSet]
    exact (((Real.continuous_rpow_const hp₀.le).comp hZ.abs).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  let v := newtonFirstOrderSize w
  have hv₀ (x : E 5) : 0 ≤ v x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hv := newton_first_order_size_continuous hw
  have hiv : IntegrableOn (fun x => |v x|^p) K volume := ((Real.continuous_rpow_const hp₀.le).comp hv.abs).continuousOn.integrableOn_compact hK
  have hh (x : E 5) (hx : x ∈ K) : |v x| ≤ ∫ y, k y*u (x+y) := by
    have hconv : (∫ y, k y*u (x+y)) = ∫ y, k (y-x)*u y := by
      have h := integral_add_right_eq_self (μ := volume) (fun y => k (y-x)*u y) x
      simpa only [add_sub_cancel_right,add_comm x] using h
    have hcap : (∫ y, k (y-x)*u y) = ∫ y in G, k (y-x)*|Z y| := by
      rw [←integral_indicator ho.measurableSet]
      apply integral_congr_ae (ae_of_all _ (fun y => ?_))
      by_cases h : y ∈ G <;> simp [h,u]
    have hval (y : E 5) (hy : y ∈ G) : k (y-x) = L*newtonLowerMajorant (y-x) := by
      apply indicator_of_mem
      apply mem_closedBall_zero_iff.mpr
      exact (norm_sub_le y x).trans (by linarith only [hs y hy,hr x hx])
    rw [abs_of_nonneg (hv₀ x),hconv,hcap]
    have hf := newton_first_order_majorized ho hb hw hZ hfar he x
    refine hf.trans_eq ?_
    rw [←integral_const_mul]
    apply setIntegral_congr_fun ho.measurableSet
    intro y hy
    change L*(|Z y| * newtonLowerMajorant (y-x)) = k (y-x)*|Z y|
    rw [hval y hy]
    ring
  have h := newton_local_convolution_bound hp hk hk₀ hi hu hu₀ hbound hiu hK.measurableSet hiv hh
  simp_rw [abs_of_nonneg (hv₀ _)] at h
  rw [hup,integral_indicator ho.measurableSet] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg (Z y)) _)) _))

/-- The uniform first-order estimate uses only the physical conductor
source. It applies on compact sets crossing walls or meeting the axis. -/
theorem PhysicalData.poloidal_newton_first_order_power (d : PhysicalData) (geo : Geometry d.conductor)
    {K : Set (E 5)} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p t : ℝ}, 1 < p → 0 ≤ t → d.TransmissionRegularity → d.InteriorExtensionsAgree →
      d.VacuumHarmonicity → MatchedSpatialExtensions 2 d.conductor5 (d.w t) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      (∫ x in K, newtonFirstOrderSize (d.w t) x^p)^(1/p) ≤ C*(∫ y in d.conductor5, |laplacian (d.wInterior t) y|^p)^(1/p) := by
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨C,hC,H⟩ := bounded_source_newton_first_order_power hG.1 hG.2 hK
  refine ⟨C,hC,?_⟩
  intro p t hp ht htr hm hv hwall hfar
  obtain ⟨Z,hZ,he⟩ := d.continuous_poloidal_source geo hm ht hwall
  have h := H hp (htr t ht).1 hZ hfar (fun q =>
    (d.distributional_poloidal_laplacian geo htr hm hv ht hwall q).2.trans (setIntegral_congr_fun hG.1.measurableSet
      (fun y hy => congrArg (· * q y) (he hy).symm)))
  exact h.trans_eq (congrArg (fun a : ℝ => C*a^(1/p)) (setIntegral_congr_fun hG.1.measurableSet (fun y hy => congrArg (fun a : ℝ => |a|^p) (he hy))))

end Cowling
