module

public import Cowling.ClassicalVacuumCoreFlux
public import Cowling.ClassicalVacuumCoreMass

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- Strong convergence in square norm passes to an integral pairing with
any fixed square-integrable test. -/
theorem integral_pair_of_square_convergence {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {ν : Measure α} {a : ℕ → α → F} {u g : α → F}
    (ma : ∀ n, MemLp (a n) 2 ν) (mu : MemLp u 2 ν) (mg : MemLp g 2 ν)
    (lim : Tendsto (fun n => eLpNorm (fun x => a n x-u x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (a n x) (g x) ∂ν) atTop (𝓝 (∫ x, inner ℝ (u x) (g x) ∂ν)) := by
  have cv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ma u mu).mpr lim
  have pair {v : α → F} (m : MemLp v 2 ν) :
      inner ℝ (m.toLp v) (mg.toLp g) = ∫ x, inner ℝ (v x) (g x) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp,mg.coeFn_toLp] with x h₁ h₂
    rw [h₁,h₂]
  have cont := cv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := mg.toLp g))
  rw [pair mu] at cont
  exact cont.congr (fun n => pair (ma n))

theorem integral_mul_of_square_convergence {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a : ℕ → α → ℝ} {u g : α → ℝ} (ma : ∀ n, MemLp (a n) 2 ν) (mu : MemLp u 2 ν) (mg : MemLp g 2 ν)
    (lim : Tendsto (fun n => eLpNorm (fun x => a n x-u x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x*g x ∂ν) atTop (𝓝 (∫ x, u x*g x ∂ν)) := by
  simpa only [Real.inner_apply,mul_comm] using integral_pair_of_square_convergence ma mu mg lim

theorem bounded_set_memLp_of_continuous {n : ℕ} {T : Set (E n)} {F : Type*} [NormedAddCommGroup F]
    (mT : MeasurableSet T) (bT : Bornology.IsBounded T) {b : E n → F} (hb : Continuous b) (p : ℝ≥0∞) :
    MemLp b p (volume.restrict T) := by
  let : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  obtain ⟨B,hB⟩ := bT.isCompact_closure.exists_bound_of_continuousOn hb.continuousOn
  exact MemLp.of_bound hb.aestronglyMeasurable B ((ae_restrict_mem mT).mono (fun x hx => hB x (subset_closure hx)))

/-- The signed integrals of the classical normal derivatives of the harmonic
approximants converge against every compact test to the variational flux. -/
theorem VacuumCoreExhaustion.Extension.normal_pair_limit {G : Set (E 5)} {hw : SmoothBoundary G}
    {X : VacuumCoreExhaustion G} {g v L} (h : X.Extension g v L) (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {b : ℕ → E 5 → ℝ}
    (reg : ∀ n, ContDiff ℝ ∞ (b n) ∧ VacuumHarmonicExtension (closure G)ᶜ (b n) (b n))
    (der : Tendsto (fun n => eLpNorm (fun x => gradient (b n) x-L x) 2 volume) atTop (𝓝 0))
    (f : VacuumEnergyTest ⊤) :
    Tendsto (fun n => ∫ x, f x*((reg n).2.selfProfile (reg n).1).normalDerivative A ho hb x ∂(A.measure : Measure (E 5)))
      atTop (𝓝 (vacuumCoreFlux G L g f)) := by
  let D := (closure G)ᶜ
  let T := tsupport (f : E 5 → ℝ) ∩ D
  let μ := volume.restrict T
  have mT : MeasurableSet T := (isClosed_tsupport _).measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := f.hasCompactSupport.isBounded.subset inter_subset_left
  have finite (n) := bounded_set_memLp_of_continuous mT bT (cartesian_gradient_continuous ((reg n).1.of_le (by simp))) 2
  have lim : Tendsto (fun n => eLpNorm (fun x => gradient (b n) x-L x) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞))) der (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have cv := (integral_pair_of_square_convergence finite ((Lp.memLp L).restrict T) ((vacuum_test_gradient_memLp f).restrict T) lim).neg
  have cut (W : E 5 → E 5) : (∫ x in D, inner ℝ (W x) (gradient f x)) = ∫ x in T, inner ℝ (W x) (gradient f x) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closure.isOpen_compl.measurableSet inter_subset_right
    intro x hx
    have out : x ∉ tsupport (f : E 5 → ℝ) := fun hx' => hx.2 ⟨hx',hx.1⟩
    rw [image_eq_zero_of_notMem_tsupport (fun h => out (cartesian_gradient_support f h)),inner_zero_right]
  rw [h.flux_eq_exterior ho hw f,cut]
  apply cv.congr
  intro n
  let H := (reg n).2.selfProfile (reg n).1
  have green := A.harmonic_surface ho H.harmonic H.regularAtWall (H.normalDerivative_spec A ho hb).2 f.contDiff f.hasCompactSupport
  exact (congrArg Neg.neg (cut (gradient (b n))).symm).trans green

/-- A supplied classical harmonic field and the core limit have the same
normal flux on every wall, including fluxes tested by nonlinear data. -/
theorem VacuumCoreExhaustion.Extension.flux_of_classical {G : Set (E 5)} {hw : SmoothBoundary G}
    {X : VacuumCoreExhaustion G} {g v L} (h : X.Extension g v L) (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (f : VacuumEnergyTest ⊤) (H : ClassicalDirichletProfile G f) :
    vacuumCoreFlux G L g f = ∫ x, g x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5)) := by
  obtain ⟨b,reg,face,_,der⟩ := h.boundary_approximation A ho hb ho.measurableSet hb
  have left := h.normal_pair_limit A ho hb reg der f
  have right := integral_mul_of_square_convergence (fun n => A.continuous_memLp hb (reg n).1.continuous _)
    (A.continuous_memLp hb g.continuous _) (A.continuous_memLp hb (H.normalDerivative_spec A ho hb).1 _) face
  apply tendsto_nhds_unique left (right.congr _)
  intro n
  exact H.surface_symmetry ((reg n).2.selfProfile (reg n).1) A ho hb
    (fun x _ => ⟨f,f.contDiff.contDiffAt,EventuallyEq.rfl⟩) (fun x _ => ⟨b n,(reg n).1.contDiffAt.of_le (by simp),EventuallyEq.rfl⟩)

/-- For any compact twice continuously differentiable lift, its core flux
equals the ordinary wall derivative plus the vacuum source tested against
the weak harmonic extension. -/
theorem VacuumCoreExhaustion.Extension.poisson_pair {G K : Set (E 5)} {hw : SmoothBoundary G}
    {X : VacuumCoreExhaustion G} {g v L} (h : X.Extension g v L) (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hK : IsCompact K) (f : VacuumEnergyTest ⊤)
    (hf : ContDiff ℝ 2 (f : E 5 → ℝ)) (support : ∀ x ∈ (closure G)ᶜ, x ∉ K → laplacian f x = 0) :
    vacuumCoreFlux G L g f = (∫ x, g x*fderiv ℝ (f : E 5 → ℝ) x (A.normal x) ∂(A.measure : Measure (E 5)))+
      ∫ x in K ∩ (closure G)ᶜ, v x*laplacian f x := by
  let D := (closure G)ᶜ
  let T := K ∩ D
  let μ := volume.restrict T
  let ν : Measure (E 5) := A.measure
  let N (x : E 5) := fderiv ℝ (f : E 5 → ℝ) x (A.normal x)
  have nreg : Continuous N := (hf.continuous_fderiv (by decide)).clm_apply A.normal_continuous
  have mT : MeasurableSet T := hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := hK.isBounded.subset inter_subset_left
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict T from rfl,Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  obtain ⟨b,reg,face,bulk,der⟩ := h.boundary_approximation A ho hb mT bT
  have pair := h.normal_pair_limit A ho hb reg der f
  have tr := integral_mul_of_square_convergence (fun n => A.continuous_memLp hb (reg n).1.continuous _)
    (A.continuous_memLp hb g.continuous _) (A.continuous_memLp hb nreg _) face
  have p2 : (2:ℝ≥0∞) ≤ VacuumPotentialExponent := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  have src := integral_mul_of_square_convergence (fun n => bounded_set_memLp_of_continuous mT bT (reg n).1.continuous _)
    (show MemLp (v : E 5 → ℝ) 2 μ from ((Lp.memLp v).restrict T).mono_exponent p2)
    (bounded_set_memLp_of_continuous mT bT (continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt hf.contDiffAt)) _) bulk
  apply tendsto_nhds_unique pair ((tr.add src).congr _)
  intro n
  let H := (reg n).2.selfProfile (reg n).1
  let Q := H.normalDerivative A ho hb
  have green := (A.exterior_second_green ho H.harmonic.regular H.regularAtWall (H.normalDerivative_spec A ho hb).2 hf f.hasCompactSupport).2
  have eq : (∫ x in D, b n x*laplacian f x-f x*laplacian (b n) x) = ∫ x in T, b n x*laplacian f x := by
    apply Eq.trans (setIntegral_congr_fun isClosed_closure.isOpen_compl.measurableSet (g := fun x => b n x*laplacian f x) _)
    · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closure.isOpen_compl.measurableSet inter_subset_right
      intro x hx
      rw [support x hx.1 (fun hx' => hx.2 ⟨hx',hx.1⟩),mul_zero]
    · intro x hx
      change b n x*laplacian f x-f x*laplacian (b n) x = b n x*laplacian f x
      rw [(reg n).2.harmonic x hx,mul_zero,sub_zero]
  change -(∫ x in D, b n x*laplacian f x-f x*laplacian (b n) x) = ∫ x, b n x*N x-f x*Q x ∂ν at green
  rw [eq,integral_sub (f := fun x => b n x*N x) (g := fun x => f x*Q x) (A.integrable_continuous hb ((reg n).1.continuous.mul nreg))
    (A.integrable_continuous hb (f.continuous.mul (H.normalDerivative_spec A ho hb).1))] at green
  change (∫ x, b n x*N x ∂ν)+(∫ x in T, b n x*laplacian f x) = ∫ x, f x*Q x ∂ν
  linarith only [green]

end Cowling
