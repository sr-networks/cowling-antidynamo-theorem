module

public import Cowling.ClassicalLiftedSymmetry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling

/-- Splitting off the last coordinate gives the height and the full horizontal
Euclidean vector. This works in physical space and in the lifted space. -/
def heightHorizontal (n : ℕ) : E (n+1) ≃ᵐ ℝ × E n :=
  ((MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

theorem heightHorizontal_volume (n : ℕ) : MeasurePreserving (heightHorizontal n) volume volume := by
  let h := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
  exact h.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).comp
    (PiLp.volume_preserving_ofLp (Fin (n+1))))

theorem heightHorizontal_fst (n : ℕ) (x : E (n+1)) : (heightHorizontal n x).1 = x (Fin.last n) := rfl

theorem heightHorizontal_snd (n : ℕ) (x : E (n+1)) (i : Fin n) : (heightHorizontal n x).2 i = x i.castSucc := by
  change x ((Fin.last n).succAbove i) = _
  rw [Fin.succAbove_last]

theorem horizontal_norm_five (x : E 5) : ‖(heightHorizontal 4 x).2‖ = rho5 x := by
  rw [rho5,←Real.sqrt_sq (norm_nonneg (heightHorizontal 4 x).2),EuclideanSpace.real_norm_sq_eq]
  simp only [heightHorizontal_snd,rhoSquared5]

theorem horizontal_norm_three (x : E 3) : ‖(heightHorizontal 2 x).2‖^2 = rhoSquared3 x := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp only [heightHorizontal_snd,rhoSquared3]
  rfl

/-- Four-dimensional radial integration equals planar radial integration with
one extra factor of the squared radius and the angular constant pi. -/
theorem radial_four_two_integral (f : ℝ → ℝ) :
    (∫ y : E 4, f ‖y‖) = Real.pi*(∫ x : E 2, ‖x‖^2*f ‖x‖) := by
  have h4 : (volume : Measure (E 4)).real (Metric.ball 0 1) = Real.pi^2/2 := by
    rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    norm_num [finrank_euclideanSpace_fin,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2/2)]
  have h2 : (volume : Measure (E 2)).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real,Real.pi_pos.le]
  have H := integral_fun_norm_addHaar (volume : Measure (E 2)) (fun r => r^2*f r)
  rw [integral_fun_norm_addHaar (volume : Measure (E 4)) f,H,h4,h2]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul,nsmul_eq_mul]
  norm_num
  have he : (fun r : ℝ => r^3*f r) = fun r => r*(r^2*f r) := funext (fun r => by ring)
  rw [he]
  ring

/-- Physical and lifted cylindrical integration agree on every integrable
axisymmetric profile with their precise area constant. -/
theorem lifted_cylindrical_integral (f : ℝ → ℝ → ℝ)
    (h₅ : Integrable (fun x : E 5 => f (x 4) (rho5 x)) volume)
    (h₃ : Integrable (fun x : E 3 => rhoSquared3 x*f (x 2) (Real.sqrt (rhoSquared3 x))) volume) :
    (∫ x : E 5, f (x 4) (rho5 x)) =
      Real.pi*(∫ x : E 3, rhoSquared3 x*f (x 2) (Real.sqrt (rhoSquared3 x))) := by
  let A := fun p : ℝ × E 4 => f p.1 ‖p.2‖
  let B := fun p : ℝ × E 2 => ‖p.2‖^2*f p.1 ‖p.2‖
  have hA : A ∘ heightHorizontal 4 = fun x : E 5 => f (x 4) (rho5 x) := by
    funext x
    simp only [A,Function.comp_apply,heightHorizontal_fst,horizontal_norm_five]
    rfl
  have hB : B ∘ heightHorizontal 2 = fun x : E 3 => rhoSquared3 x*f (x 2) (Real.sqrt (rhoSquared3 x)) := by
    funext x
    have hn := congrArg Real.sqrt (horizontal_norm_three x)
    rw [Real.sqrt_sq (norm_nonneg _)] at hn
    simp only [B,Function.comp_apply,heightHorizontal_fst,hn,Real.sq_sqrt (Weak.rhoSquared3_nonneg x)]
    rfl
  have ha := ((heightHorizontal_volume 4).integrable_comp_emb (heightHorizontal 4).measurableEmbedding (g := A)).mp (hA ▸ h₅)
  have hb := ((heightHorizontal_volume 2).integrable_comp_emb (heightHorizontal 2).measurableEmbedding (g := B)).mp (hB ▸ h₃)
  rw [←hA,←hB]
  change (∫ x, A (heightHorizontal 4 x)) = Real.pi*(∫ x, B (heightHorizontal 2 x))
  rw [(heightHorizontal_volume 4).integral_comp' A,(heightHorizontal_volume 2).integral_comp' B,
    Measure.volume_eq_prod,Measure.volume_eq_prod] at *
  rw [integral_prod A ha,integral_prod B hb,←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fun z => radial_four_two_integral (f z)))


theorem physicalSlice_norm (x : E 5) : ‖physicalSlice x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Weak.norm3_sq,lifted_norm_sq]
  have hr : 0 ≤ rhoSquared5 x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp [physicalSlice,rho5,Real.sq_sqrt hr]

theorem PhysicalData.lifted_conductor_open_bounded (d : PhysicalData) (geo : Weak.Geometry d.conductor) :
    IsOpen d.conductor5 ∧ Bornology.IsBounded d.conductor5 := by
  obtain ⟨R,hR⟩ := geo.bounded.exists_norm_le
  refine ⟨geo.isOpen.preimage (show Continuous physicalSlice by unfold physicalSlice rho5 rhoSquared5; fun_prop),
    isBounded_iff_forall_norm_le.mpr ⟨R,?_⟩⟩
  intro x hx
  rw [←physicalSlice_norm x]
  exact hR _ hx

theorem lifted_laplacian_continuousAt {u : E 5 → ℝ} {x : E 5} (h : ContDiffAt ℝ 2 u x) :
    ContinuousAt (laplacian u) x := by
  unfold laplacian
  apply tendsto_finsetSum
  intro i _
  let h₁ : ContDiffAt ℝ 1 (spatialPartial i u) x := (h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  exact ((h₁.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt

/-- Integrating a continuous rotation-invariant scalar on the lifted conductor
equals its radius-squared physical integral times pi. Symmetry is required
only when the points lie over the conductor. -/
theorem PhysicalData.lifted_conductor_integral (d : PhysicalData) (geo : Weak.Geometry d.conductor) {v : E 5 → ℝ}
    (hcont : ContinuousOn v (closure d.conductor5))
    (hs : ∀ y ∈ d.conductor5, ∀ p : E 5, rhoSquared5 p = rhoSquared5 y → p 4 = y 4 → v p = v y)
    (hthree : IntegrableOn (fun x : E 3 => rhoSquared3 x*v (liftPhysical x)) d.conductor) :
    IntegrableOn v d.conductor5 ∧ (∫ y in d.conductor5, v y) = Real.pi*(∫ x in d.conductor, rhoSquared3 x*v (liftPhysical x)) := by
  classical
  let F := d.conductor5.indicator v
  let f := fun z r : ℝ => F !₂[r,0,0,0,z]
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  have hi := (hcont.integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set (subset_closure (s := d.conductor5))
  have he (y : E 5) : f (y 4) (rho5 y) = F y := by
    let p : E 5 := !₂[rho5 y,0,0,0,y 4]
    have h₀ : 0 ≤ rhoSquared5 y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hr : rhoSquared5 p = rhoSquared5 y := by
      calc rhoSquared5 p = (rho5 y)^2 := by simp [p,rhoSquared5,Fin.sum_univ_succ]
           _ = rhoSquared5 y := Real.sq_sqrt h₀
    have hz : p 4 = y 4 := rfl
    have hm : p ∈ d.conductor5 ↔ y ∈ d.conductor5 := by
      simp only [PhysicalData.conductor5,mem_preimage,physicalSlice,rho5,hr,hz]
    change d.conductor5.indicator v p = d.conductor5.indicator _ y
    by_cases hy : y ∈ d.conductor5
    · simp only [indicator_of_mem hy,indicator_of_mem (hm.mpr hy)]
      exact hs y hy p hr hz
    · simp [hy,hm.not.mpr hy]
  let g := fun x : E 3 => rhoSquared3 x*v (liftPhysical x)
  have hphys (x : E 3) : rhoSquared3 x*f (x 2) (Real.sqrt (rhoSquared3 x)) = d.conductor.indicator g x := by
    have hsx : rho5 (liftPhysical x) = Real.sqrt (rhoSquared3 x) := by
      simp [rho5,rhoSquared5,Fin.sum_univ_succ,liftPhysical,rhoSquared3]
    rw [←hsx,show f (x 2) (rho5 (liftPhysical x)) = F (liftPhysical x) from he _]
    by_cases hx : x ∈ d.conductor
    · simp [F,g,hx,(d.mem_lift_conductor geo x).mpr hx]
    · simp [F,hx,(d.mem_lift_conductor geo x).not.mpr hx]
  have h5 := (integrable_indicator_iff ho.measurableSet).mpr hi
  have h3 := (integrable_indicator_iff geo.isOpen.measurableSet).mpr hthree
  have hv := lifted_cylindrical_integral f (by simpa only [he,F] using h5) (by simpa only [hphys,g] using h3)
  refine ⟨hi,?_⟩
  simpa only [he,F,hphys,g,integral_indicator ho.measurableSet,
    integral_indicator geo.isOpen.measurableSet] using hv

/-- The lifted poloidal dissipation equals pi times the physical squared
azimuthal-current integral, with its cylindrical weight. All integrations
are over the original conductor or its specified lift. -/
theorem PhysicalData.poloidalDissipation_change_of_variables (d : PhysicalData) (geo : Weak.Geometry d.conductor)
    {t : ℝ} (hs : Axisymmetric5 (d.wInterior t))
    (hc : ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (hthree : IntegrableOn (fun x : E 3 => rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2) d.conductor) :
    IntegrableOn (fun y => (laplacian (d.wInterior t) y)^2) d.conductor5 ∧
    d.poloidalDissipation5 t =
      Real.pi*(∫ x in d.conductor, rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2) := by

  exact d.lifted_conductor_integral geo
    (fun y hy => ((lifted_laplacian_continuousAt (hc y hy)).pow 2).continuousWithinAt)
    (fun y hy _ hρ hz => congrArg (· ^ (2:ℕ)) (lifted_laplacian_invariant hs (hc _ (subset_closure hy)) hρ hz)) hthree

/-- The square of the lifted poloidal Laplacian has an exponentially decaying
integral on each unit time slab. The constants come from the physical weak
energy theorem and require no bounds on time derivatives of the coefficients. -/
theorem lifted_laplacian_window_decay (d : PhysicalData) (geo : Weak.Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Weak.Coefficients}
    (hc : Weak.Admissible d.conductor c a M L) {B J : ℝ → Weak.Field}
    (sol : Weak.Solution d.conductor c B J) (hs : Weak.Axisymmetric (B 0)) (hrot : d.AxisymmetricData)
    (hJ : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), J t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t))
    (hw : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (hq : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ x ∈ d.conductor, DifferentiableAt ℝ (d.qInterior t) (liftPhysical x)) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ≥ (0:ℝ), (∫ t in Ioc s (s+1), d.poloidalDissipation5 t)
      ≤ C*Real.exp (-σ*s)*‖B 0‖^2 := by
  have hreg := (hw.and hq).mono (fun t h x hx =>
    And.intro (h.1 _ (subset_closure ((d.mem_lift_conductor geo x).mpr hx))) (h.2 x hx))
  obtain ⟨C,σ,hC,hσ,hdec⟩ := classical_laplacian_window_decay d geo ha hM hL hc sol hs hrot hJ hreg
  refine ⟨Real.pi*C,σ,mul_pos Real.pi_pos hC,hσ,?_⟩
  intro s hs₀
  let g := fun t => ∫ x in d.conductor, rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2
  have hμ := Measure.restrict_mono (show Ioc s (s+1) ⊆ Ici (0:ℝ) from fun _ z => hs₀.trans z.1.le) (le_refl volume)
  have he : d.poloidalDissipation5 =ᵐ[volume.restrict (Ioc s (s+1))] fun t => Real.pi*g t := by
    filter_upwards [ae_mono hμ hJ,ae_mono hμ hw,ae_mono hμ hreg,ae_restrict_mem measurableSet_Ioc] with t hj htw hr ht
    have hax := (hrot t (hs₀.trans ht.1.le)).2.2.1
    have hi := (classical_laplacian_current_integral d geo.isOpen.measurableSet hax hj hr).1
    exact (d.poloidalDissipation_change_of_variables geo hax htw hi).2
  rw [integral_congr_ae he,integral_const_mul]
  calc _ ≤ Real.pi*(C*Real.exp (-σ*s)*‖B 0‖^2) := mul_le_mul_of_nonneg_left (hdec s hs₀) Real.pi_pos.le
       _ = _ := by ring

/-- Axisymmetry carries second spatial regularity on the physical slice to
every point of the closed five-dimensional conductor with the same radius
and height. This includes the axis and the lifted conductor wall. -/
theorem lifted_regularity_of_physical_slice (d : PhysicalData) {u : E 5 → ℝ}
    (hs : Axisymmetric5 u) (h : ∀ x ∈ closure d.conductor, ContDiffAt ℝ 2 u (liftPhysical x))
    {y : E 5} (hy : y ∈ closure d.conductor5) : ContDiffAt ℝ 2 u y := by
  have hmap : MapsTo physicalSlice d.conductor5 d.conductor := fun _ he => he
  have hx := h (physicalSlice y) (hmap.closure (show Continuous physicalSlice by
    unfold physicalSlice rho5 rhoSquared5
    fun_prop) hy)
  have hr : rhoSquared5 y = rhoSquared5 (liftPhysical (physicalSlice y)) := by
    have hn : 0 ≤ rhoSquared5 y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc rhoSquared5 y = (rho5 y)^2 := (Real.sq_sqrt hn).symm
         _ = _ := by simp [liftPhysical,physicalSlice,rhoSquared5,Fin.sum_univ_succ]
  obtain ⟨R,hyR,hR⟩ := lifted_radius_isometry hr (show y 4 = liftPhysical (physicalSlice y) 4 by rfl)
  have he : u ∘ R = u := funext (fun v => hs (R v) v (hR v).1 (hR v).2)
  rw [←hyR] at hx
  rw [←he]
  exact hx.comp y R.contDiff.contDiffAt

/-- For the actual classical Faraday trajectory the lifted poloidal current
dissipation over every unit time interval decays at a rate controlled by
the initial physical magnetic energy. -/
theorem ClassicalFaradayRealization.lifted_current_decay {d : PhysicalData} (h : ClassicalFaradayRealization d)
    (geo : Weak.Geometry d.conductor) {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Weak.Admissible d.conductor d.weakCoefficients a M L) (hs : d.AxisymmetricData)
    (hw : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor, ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x))
    (hq : ∀ t > (0:ℝ), ∀ x ∈ d.conductor, DifferentiableAt ℝ (d.qInterior t) (liftPhysical x)) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ≥ (0:ℝ), (∫ t in Ioc s (s+1), d.poloidalDissipation5 t)
      ≤ C*Real.exp (-σ*s)*d.magneticEnergy 0 := by
  have hreg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ y ∈ closure d.conductor5,
      ContDiffAt ℝ 2 (d.wInterior t) y := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht _ hy =>
      lifted_regularity_of_physical_slice d (hs t (le_of_lt ht)).2.2.1 (hw t ht) hy)
  have htor : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ x ∈ d.conductor,
      DifferentiableAt ℝ (d.qInterior t) (liftPhysical x) := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    exact ae_restrict_of_forall_mem measurableSet_Ioi hq
  rw [(d.energy_of_field_representative (h.magnetic 0 le_rfl)).2]
  exact lifted_laplacian_window_decay d geo ha hM hL hc h.solution h.symmetric hs
    (ae_restrict_of_forall_mem measurableSet_Ici h.current) hreg htor

end Cowling
