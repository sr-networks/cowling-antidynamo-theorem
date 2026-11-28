module

public import Cowling.WeakPhysicalToroidalMass
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! The toroidal circulation of a weak magnetic field is constant on each
connected open vacuum component. The proof localizes the distributional curl
before taking limits of smooth rotation-equivariant approximations. -/

noncomputable section

open Filter Function Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak



/-- A mollifier supported inside the open vacuum sees zero curl even at an
initial time when the magnetic field has no global square-integrable curl. -/
theorem vacuum_mollified_curl {G : Set (E 3)} {b : Field} (hb : VacuumInitial G b)
    {κ : E 3 → ℝ} (hk : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) {r : ℝ}
    (hs : support κ ⊆ Metric.ball 0 r) {x : E 3} (hball : Metric.closedBall x r ⊆ (closure G)ᶜ) :
    curl3 (smoothField κ b) x = 0 := by
  ext i
  rw [mollified_curl_pair b hk hK]
  apply hb.2
  apply Subset.trans _ hball
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hn : κ (x-y) ≠ 0 := by
    intro hz
    apply hy
    change κ (x-y) • EuclideanSpace.single i 1 = 0
    rw [hz,zero_smul]
  have h := hs hn
  rw [Metric.mem_ball,dist_zero_right] at h
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]; exact h.le

/-- For a smooth equivariant field the gradient of circulation vanishes wherever
the physical curl vanishes, including points on the rotation axis. -/
theorem smooth_vacuum_circulation_derivative {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) {x : E 3} (hc : curl3 f x = 0) :
    fderiv ℝ (fun y => toroidalAmplitude y (f y)) x = 0 := by
  let F := fun y => toroidalAmplitude y (f y)
  have hd (k : Fin 3) : DifferentiableAt ℝ (fun y => f y k) x := ((EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).differentiable.comp hf) x
  let e := fun k : Fin 3 => EuclideanSpace.single (𝕜 := ℝ) k 1
  have hform (k) : fderiv ℝ F x (e k) =
      x 0*spatialPartial k (fun y => f y 1) x+(e k) 0*f x 1-
      (x 1*spatialPartial k (fun y => f y 0) x+(e k) 1*f x 0) := by
    let P (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)
    have h := ((((P 0).hasFDerivAt.mul (hd 1).hasFDerivAt).sub
      ((P 1).hasFDerivAt.mul (hd 0).hasFDerivAt)).fderiv)
    change fderiv ℝ F x = _ at h
    rw [h]
    simp [P,e,spatialPartial]
  have hrot := infinitesimal_rotation hf ha x
  have hc₀ : spatialPartial 1 (fun y => f y 2) x-spatialPartial 2 (fun y => f y 1) x = 0 := congrArg (fun v : E 3 => v 0) hc
  have hc₁ : spatialPartial 2 (fun y => f y 0) x-spatialPartial 0 (fun y => f y 2) x = 0 := congrArg (fun v : E 3 => v 1) hc
  have hc₂ : spatialPartial 0 (fun y => f y 1) x-spatialPartial 1 (fun y => f y 0) x = 0 := congrArg (fun v : E 3 => v 2) hc
  have hz (k : Fin 3) : fderiv ℝ F x (e k) = 0 := by
    rw [hform]
    fin_cases k
    · have h := hrot 0
      simp only [Matrix.cons_val_zero] at h
      simp [e,EuclideanSpace.single,sub_eq_zero.mp hc₂]
      linarith only [h]
    · have h := hrot 1
      change _ = f x 0 at h
      simp [e,EuclideanSpace.single,←sub_eq_zero.mp hc₂]
      linarith only [h]
    · have h := hrot 2
      change _ = 0 at h
      simp [e,EuclideanSpace.single,←sub_eq_zero.mp hc₀,sub_eq_zero.mp hc₁]
      linarith only [h]
  ext v
  have hv : v = v 0 • e 0+v 1 • e 1+v 2 • e 2 := by ext k; fin_cases k <;> simp [e,EuclideanSpace.single]
  change fderiv ℝ F x v = 0
  conv_lhs => rw [hv]
  simp only [map_add,map_smul,hz,smul_zero,add_zero]

/-- Local eventual equality of a sequence propagates between any two points
of a connected open region. The index at which equality starts can depend on the points. -/
theorem connected_eventual_equality {D : Set (E 3)} (hD : IsOpen D) (hc : IsPreconnected D)
    (u : ℕ → E 3 → ℝ) (hloc : ∀ x ∈ D, ∃ r > 0, ∀ y ∈ Metric.ball x r,
      (fun n => u n x) =ᶠ[atTop] fun n => u n y) {p q : E 3} (hp : p ∈ D) (hq : q ∈ D) :
    (fun n => u n p) =ᶠ[atTop] fun n => u n q := by
  let R := fun x => (fun n => u n p) =ᶠ[atTop] fun n => u n x
  have ho (P : E 3 → Prop)
      (hP : ∀ x y, ((fun n => u n x) =ᶠ[atTop] fun n => u n y) → P x → P y) :
      IsOpen (D ∩ {x | P x}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r,hr,hl⟩ := hloc x hx.1
    exact inter_mem (hD.mem_nhds hx.1) (mem_of_superset (Metric.ball_mem_nhds x hr) (fun y hy => hP x y (hl y hy) hx.2))
  let U := D ∩ {x | R x}
  let V := D ∩ {x | ¬R x}
  have hu : IsOpen U := ho R (fun _ _ h hy => hy.trans h)
  have hv : IsOpen V := ho (fun x => ¬R x) (fun _ _ h hy hz => hy (hz.trans h.symm))
  have hdis : Disjoint U V := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hcover : D ⊆ U ∪ V := fun x hx => by
    by_cases h : R x
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  rcases IsPreconnected.subset_or_subset hu hv hdis hcover hc with H | H
  · exact (H hq).2
  · exact False.elim ((H hp).2 EventuallyEq.rfl)

/-- Global vacuum compatibility and rotation symmetry force one constant
circulation on each connected open vacuum region for every finite-energy field. -/
theorem vacuum_circulation_constant {G D : Set (E 3)} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hv : D ⊆ (closure G)ᶜ) {b : Field} (hb : VacuumInitial G b) (ha : Axisymmetric b) :
    ∃ A : ℝ, (∀ᵐ x ∂volume.restrict D, toroidalAmplitude x (b x) = A) ∧ HasToroidalComponent D b A ∧
      ((∃ x ∈ D, rhoSquared3 x = 0) → A = 0) := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n) : 0 < ε n := by dsimp [ε]; positivity
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ κ : E 3 → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      (∀ θ x, κ (rotate θ x) = κ x) ∧ support κ ⊆ Metric.ball 0 (ε n) ∧
      ∃ hm : MemLp (smoothField κ b) 2 volume, ‖hm.toLp _-b‖ ≤ ε n := by
    obtain ⟨d,hd,h⟩ := smoothField_approximation_radius b (he n)
    obtain ⟨κ,hk,hK,hp,hu,hs,hr⟩ := exists_radial_kernel _ (lt_min hd (he n))
    exact ⟨κ,hk,hK,hr,hs.trans (Metric.ball_subset_ball (min_le_right _ _)),
      h _ hk hK hp hu (hs.trans (Metric.ball_subset_ball (min_le_left _ _)))⟩
  choose κ hk hK hr hs hmem hh using hex
  let f (n) := smoothField (κ n) b
  have hconv : Tendsto (fun n => (hmem n).toLp (f n)) atTop (𝓝 b) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hh he₀)
  obtain ⟨m,hmo,hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  let u := fun n x => toroidalAmplitude x (f (m n) x)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (toroidalAmplitude x (b x))) := by
    filter_upwards [hsub,ae_all_iff.mpr (fun n => (hmem (m n)).coeFn_toLp)] with x hx hy
    have hc : Continuous (toroidalAmplitude x) := by unfold toroidalAmplitude; fun_prop
    exact (hc.tendsto _).comp (hx.congr (fun n => hy n))
  have hl (x : E 3) (hx : x ∈ D) : ∃ r > 0, ∀ y ∈ Metric.ball x r,
      (fun n => u n x) =ᶠ[atTop] fun n => u n y := by
    obtain ⟨r,hr',hB⟩ := Metric.isOpen_iff.mp hD x hx
    refine ⟨r/2,half_pos hr',?_⟩
    intro y hy
    filter_upwards [(he₀.comp hmo.tendsto_atTop).eventually (gt_mem_nhds (half_pos hr'))] with n hn
    have hsm : ContDiff ℝ ∞ (f (m n)) := (hK _).contDiff_convolution_right _ ((Lp.memLp b).locallyIntegrable (by norm_num)) (hk _)
    have hd := hsm.differentiable (by simp)
    have hrot := convolution_equivariant b ha (hk (m n)).continuous (hK _) (hr _)
    apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball x (r/2)).isPreconnected
      (f := fun z => toroidalAmplitude z (f (m n) z)) ?_ ?_ (Metric.mem_ball_self (half_pos hr')) hy
    · let P (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)
      exact (((P 0).differentiable.mul ((P 1).differentiable.comp hd)).sub
        ((P 1).differentiable.mul ((P 0).differentiable.comp hd))).differentiableOn
    · intro z hz
      apply smooth_vacuum_circulation_derivative hd hrot
      apply vacuum_mollified_curl hb (hk _) (hK _) (hs _)
      intro w hw
      apply hv
      apply hB
      change dist w x < r
      have h₁ : dist w z ≤ ε (m n) := hw
      have h₂ : dist z x < r/2 := hz
      have h₃ : ε (m n) < r/2 := hn
      linarith only [dist_triangle w z x,h₁,h₂,h₃]
  have hA : ∃ A : ℝ, (∀ᵐ x ∂volume.restrict D, toroidalAmplitude x (b x) = A) ∧
      ((∃ x ∈ D, rhoSquared3 x = 0) → A = 0) := by
    by_cases hzero : volume D = 0
    · exact ⟨0,by simp [Measure.restrict_eq_zero.mpr hzero],fun _ => rfl⟩
    obtain ⟨p,hp,hp'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hzero (ae_restrict_of_ae hlim)
    refine ⟨toroidalAmplitude p (b p),?_,?_⟩
    · filter_upwards [ae_restrict_mem hD.measurableSet,ae_restrict_of_ae hlim] with x hx hx'
      exact tendsto_nhds_unique hx' (hp'.congr' (connected_eventual_equality hD hconn u hl hp hx))
    · rintro ⟨y,hy,hy₀⟩
      unfold rhoSquared3 at hy₀
      have h0 : y 0 = 0 := by nlinarith only [hy₀,sq_nonneg (y 1)]
      have h1 : y 1 = 0 := by nlinarith only [hy₀,sq_nonneg (y 0)]
      apply tendsto_nhds_unique hp'
      apply tendsto_const_nhds.congr'
      filter_upwards [connected_eventual_equality hD hconn u hl hp hy] with n hn
      rw [hn]; simp [u,toroidalAmplitude,h0,h1]
  obtain ⟨A,h,haxis⟩ := hA
  refine ⟨A,h,?_,haxis⟩
  filter_upwards [h] with x hx
  rw [inner_unitCavityField,unitCavityField_norm_sq,hx,div_eq_mul_inv]

/-- The result applies at every rotation-symmetric solution time, including
initial data. Only the vacuum compatibility inherited by energy continuity is needed. -/
theorem solution_vacuum_circulation {G D : Set (E 3)} (hm : MeasurableSet G) (hD : D ∈ vacuumComponents G)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {t : ℝ} (ht : 0 ≤ t) (ha : Axisymmetric (B t)) :
    ∃ A : ℝ, (∀ᵐ x ∂volume.restrict D, toroidalAmplitude x (B t x) = A) ∧ HasToroidalComponent D (B t) A ∧
      ((∃ x ∈ D, rhoSquared3 x = 0) → A = 0) := by
  have ho := (vacuumComponent_open_disjoint hD).1
  obtain ⟨x,_,rfl⟩ := hD
  exact vacuum_circulation_constant ho isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (solution_vacuumInitial hm sol ht) ha

/-- An unbounded vacuum component of a bounded conductor contains an axis point.
A sphere outside the conductor joins a point of the component to its axial pole. -/
theorem unbounded_vacuum_meets_axis {G D : Set (E 3)} (hb : Bornology.IsBounded G)
    (hD : D ∈ vacuumComponents G) (hu : ¬Bornology.IsBounded D) : ∃ z ∈ D, rhoSquared3 z = 0 := by
  obtain ⟨R,_,hR⟩ := hb.exists_pos_norm_le
  have hG : closure G ⊆ Metric.closedBall (0:E 3) R := closure_minimal
    (fun x hx => by simpa using hR x hx) Metric.isClosed_closedBall
  obtain ⟨p,hp,ho⟩ := Set.not_subset.mp (fun h => hu ((Metric.isBounded_closedBall (x := (0:E 3)) (r := R)).subset h))
  have hr : R < ‖p‖ := by simpa using ho
  let S := Metric.sphere (0:E 3) ‖p‖
  have hs : S ⊆ (closure G)ᶜ := by
    intro x hx h
    have h₁ : ‖x‖ = ‖p‖ := by simpa [S] using hx
    have h₂ : ‖x‖ ≤ R := by simpa using hG h
    linarith
  have hdim : 1 < Module.rank ℝ (E 3) := by
    rw [←Module.finrank_eq_rank]
    norm_num [finrank_euclideanSpace_fin]
  have hS : IsPreconnected S := isPreconnected_sphere hdim _ _
  have hpS : p ∈ S := by simp [S]
  let z : E 3 := EuclideanSpace.single 2 ‖p‖
  have hz : z ∈ S := by simp [S,z]
  obtain ⟨x,_,rfl⟩ := hD
  refine ⟨z,?_,?_⟩
  · rw [connectedComponentIn_eq hp]
    exact hS.subset_connectedComponentIn hpS hs hz
  · simp [rhoSquared3,z,EuclideanSpace.single]

/-- Finite energy and vacuum compatibility force zero exterior circulation for
a rotation-symmetric solution, at every nonnegative time at which it has that symmetry. -/
theorem solution_exterior_circulation_zero {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    (hu : ¬Bornology.IsBounded D) {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J)
    {t : ℝ} (ht : 0 ≤ t) (ha : Axisymmetric (B t)) :
    ∀ᵐ x ∂volume.restrict D, toroidalAmplitude x (B t x) = 0 := by
  obtain ⟨A,h,_,haxis⟩ := solution_vacuum_circulation geo.isOpen.measurableSet hD sol ht ha
  rwa [haxis (unbounded_vacuum_meets_axis geo.bounded hD hu)] at h

/-- The normalized physical cavity moment gives the actual mode and its entire
regularized mass for a bounded off-axis cavity at every rotation-symmetric solution time. -/
theorem solution_cavity_mode_storage {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    (hbd : Bornology.IsBounded D) (hgap : ∀ x ∈ D, rhoSquared3 x ≠ 0)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {t : ℝ} (ht : 0 ≤ t) (ha : Axisymmetric (B t))
    {W : E 3 → ℝ} {ε R : ℝ} (hW : ∀ᵐ x ∂volume.restrict D, W x = R) :
    let A := normalizedCavityMoment D (B t)
    HasToroidalComponent D (B t) A ∧ (∫ x in D, W x * massDensity ε (physicalCirculation (B t) x) ∂angularMeasure) =
      R * massDensity ε A * cavityCapacity D := by
  obtain ⟨C,_,hC,_⟩ := solution_vacuum_circulation geo.isOpen.measurableSet hD sol ht ha
  dsimp only
  rw [normalizedCavityMoment_of_component (cavity_mode_memLp geo hD hbd hgap).2 hC]
  exact ⟨hC,physical_mass_cavity_storage (vacuumComponent_open_disjoint hD).1.measurableSet hgap hC hW⟩

end Cowling.Weak
