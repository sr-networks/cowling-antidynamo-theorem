module

public import Cowling.ClassicalToroidalSmoothing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling
open Weak

/-- A bound on a compact initial time interval extends a later exponential
estimate to the earlier endpoint, with the same rate. -/
theorem UniformExpBoundFrom.extend_over_compact {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {f : ℝ → X → F} {D : Set X} {s t : ℝ} (hD : IsCompact D)
    (hc : ContinuousOn (fun q : ℝ × X => f q.1 q.2) (Icc s t ×ˢ D))
    (h : UniformExpBoundFrom f D t) : UniformExpBoundFrom f D s := by
  obtain ⟨C,σ,hC,hσ,hbound⟩ := h
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hD).exists_bound_of_continuousOn hc
  let A := max M 0*Real.exp (σ*t)
  have hA : 0 ≤ A := mul_nonneg (le_max_right ..) (Real.exp_pos _).le
  refine ⟨max C A,σ,hC.trans (le_max_left ..),hσ,?_⟩
  intro v hv x hx
  by_cases ht : t ≤ v
  · exact (hbound v ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
  · have he : 1 ≤ Real.exp (σ*t)*Real.exp (-σ*v) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]; nlinarith only [mul_nonneg hσ.le (sub_nonneg.mpr (le_of_not_ge ht))]
    have bound := hM (v,x) ⟨⟨hv,le_of_not_ge ht⟩,hx⟩
    calc ‖f v x‖ ≤ max M 0 := bound.trans (le_max_left ..)
         _ ≤ A*Real.exp (-σ*v) := by
           dsimp only [A]; rw [mul_assoc]; exact le_mul_of_one_le_right (le_max_right ..) he
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

/-- The total magnetic energy controls the space-time square norm of the
toroidal scalar on a whole unit time window. -/
theorem PhysicalData.toroidal_window_norm (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    (reg : d.ToroidalPowerRegularity) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (decay : d.MagneticEnergyBound C γ)
    {t : ℝ} (ht : 1 < t) :
    lpNorm (fun q : ℝ × E 5 => d.qInterior q.1 q.2) 2 (volume.restrict (moserCylinder d.conductor5 t 1)) ≤
      Real.sqrt (Real.pi*C)*Real.exp (-(γ/2)*(t-1)) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  let Q (q : ℝ × E 5) := d.qInterior q.1 q.2
  have qc : ContinuousOn Q (Icc (t-1) t ×ˢ closure d.conductor5) :=
    fun q hq => (reg.joint q.1 (by linarith only [ht,hq.1.1]) q.2 hq.2).continuousAt.continuousWithinAt
  have integ : IntegrableOn (fun s => ∫ x in d.conductor5, (Q (s,x))^2) (Ioc (t-1) t) := ((conductor_time_integral_continuous ho hb (qc.pow 2)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have point (v : ℝ) (hv : v ∈ Ioc (t-1) t) : (∫ x in d.conductor5, (Q (v,x))^2) ≤ Real.pi*C*Real.exp (-γ*(t-1)) := by
    have hp : 0 ≤ v := by linarith only [ht,hv.1]
    have E := decay v hp
    have h := (d.lifted_toroidal_square geo hs htr hm hp E.1).2.2
    exact (h.trans (mul_le_mul_of_nonneg_left E.2 Real.pi_pos.le)).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_time_le hγ.le hv.1.le) (mul_nonneg Real.pi_pos.le hC)))
  have hi := integral_mono_ae integ (integrableOn_const (measure_Ioc_lt_top (μ := (volume : Measure ℝ))).ne) (ae_restrict_of_forall_mem measurableSet_Ioc point)
  have length : volume.real (Ioc (t-1) t) = 1 := by rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [setIntegral_const,smul_eq_mul,length,one_mul] at hi
  apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
  rw [cylinder_two_norm_sq (moser_slab_memLp hb le_rfl qc 2),mul_pow,Real.sq_sqrt (mul_nonneg Real.pi_pos.le hC),
    sq,←Real.exp_add,show -(γ/2)*(t-1)+ -(γ/2)*(t-1) = -γ*(t-1) by ring]
  exact hi

/-- The energy bound, the exponential wall and rotation-source estimates,
and the toroidal equation give uniform exponential decay of the toroidal
scalar throughout the closed conductor. -/
theorem PhysicalData.toroidal_scalar_decay (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity)
    (equation : d.ToroidalEquation) (energy : EnergyConclusion d)
    (wall : UniformExpBoundFrom d.qInterior (frontier d.conductor5) 0)
    (force : UniformExpBoundFrom d.forcing5 (closure d.conductor5) 2) :
    UniformExpBoundFrom d.qInterior (closure d.conductor5) 2 := by
  obtain ⟨P,γ,hP,hγ,hE⟩ := energy
  obtain ⟨W,σw,hW,hσw,hw⟩ := wall
  have wall₂ : UniformExpBoundFrom d.qInterior (frontier d.conductor5) 2 :=
    ⟨W,σw,hW,hσw,fun s hs => hw s (by linarith)⟩
  obtain ⟨D,σ,hD,hσ,hd⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) wall₂ force
  obtain ⟨K,hK,smooth⟩ := d.toroidal_slab_smoothing geo hc reg equation
  let β := min (γ/2) σ
  have hβ : 0 < β := lt_min (half_pos hγ) hσ
  let V := (volume.real d.conductor5)^((2:ℝ)⁻¹)
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  let A := K*(Real.sqrt (Real.pi*P)+(D+1)*V)
  have hA : 0 ≤ A := mul_nonneg hK.le (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hV))
  apply UniformExpBoundFrom.extend_over_compact (t := 3) (d.lifted_conductor_open_bounded geo).2.isCompact_closure
    (fun q hq => (reg.joint q.1 (by linarith only [hq.1.1]) q.2 hq.2).continuousAt.continuousWithinAt)
  refine ⟨A*Real.exp β,β,mul_nonneg hA (Real.exp_pos _).le,hβ,?_⟩
  intro t ht x hx
  let v := Real.exp (-β*(t-1))
  let a := (D+1)*v
  have hv : 0 < v := Real.exp_pos _
  have ha : 0 < a := mul_pos (by linarith) hv
  have earlier : 0 ≤ t-1 := by linarith
  have data (s : ℝ) (hs : s ∈ Icc (t-1) t) : (∀ y ∈ frontier d.conductor5, |d.qInterior s y| ≤ a) ∧
      (∀ y ∈ d.conductor5, |d.forcing5 s y| ≤ a) := by
    have h := hd s (by linarith only [ht,hs.1])
    have e : Real.exp (-σ*s) ≤ v := (exp_neg_mul_le_of_time_le hσ.le hs.1).trans
      (exp_neg_mul_le_of_rate_le (min_le_right ..) earlier)
    have bound := mul_le_mul (by linarith : D ≤ D+1) e (Real.exp_pos _).le (by linarith : 0 ≤ D+1)
    exact ⟨fun y hy => (h.1 y hy).trans bound,fun y hy => (h.2 y (subset_closure hy)).trans bound⟩
  have point := smooth t (by linarith) a ha data (t,x) ⟨⟨by linarith,le_rfl⟩,hx⟩
  have normBound := (d.toroidal_window_norm geo hs htr hm reg hP hγ hE (by linarith : 1 < t)).trans
    (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_rate_le (min_le_left (γ/2) σ) earlier) (Real.sqrt_nonneg _))
  have bound := point.trans (mul_le_mul_of_nonneg_left (add_le_add normBound (le_refl (a*V))) hK.le)
  have veq : v = Real.exp β*Real.exp (-β*t) := by rw [←Real.exp_add]; dsimp only [v]; congr 1; ring
  change |d.qInterior t x| ≤ _
  calc _ ≤ K*(Real.sqrt (Real.pi*P)*v+a*V) := bound
       _ = A*Real.exp β*Real.exp (-β*t) := by dsimp only [A,a]; rw [veq]; ring

end Cowling
