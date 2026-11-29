module

public import Cowling.ClassicalVacuumCoreApproximation
public import Cowling.ClassicalWallTraceInequality

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- Squaring the real value of the square norm gives the integral of the
squared pointwise norm for any square-integrable scalar or vector field. -/
theorem integral_sq_of_eLpNorm_two {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = (eLpNorm f 2 μ).toReal^2 := by
  let v := hf.toLp f
  have eq : (∫ x, ‖f x‖^2 ∂μ) = ∫ x, ‖v x‖^2 ∂μ :=
    integral_congr_ae (hf.coeFn_toLp.symm.mono (fun x h => congrArg (fun z => ‖z‖^2) h))
  rw [eq,←Lp.norm_toLp f hf]
  simp_rw [←real_inner_self_eq_norm_sq]
  exact (L2.inner_def v v).symm

theorem squared_integral_tendsto_zero_iff {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure α} {f : ℕ → α → F} (hf : ∀ n, MemLp (f n) 2 μ) :
    Tendsto (fun n => ∫ x, ‖f n x‖^2 ∂μ) atTop (𝓝 0) ↔ Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  simp_rw [fun n => integral_sq_of_eLpNorm_two (hf n)]
  rw [←ENNReal.tendsto_toReal_zero_iff (fun n => (hf n).eLpNorm_ne_top)]
  constructor
  · intro h
    simpa only [Function.comp_def,Real.sqrt_sq ENNReal.toReal_nonneg,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h
  · intro h; simpa only [zero_pow (by decide : 2 ≠ 0)] using h.pow 2

theorem ConductorWallArea.continuous_memLp {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (hb : Bornology.IsBounded G) {f : E n → ℝ} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (A.measure : Measure (E n)) := by
  obtain ⟨M,bound⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M (A.carried.mono (fun x hx => bound x (frontier_subset_closure hx)))

/-- Local convergence in the conductor energy norm implies convergence
of the boundary traces in the square norm of the physical area measure. -/
theorem ConductorWallArea.trace_from_bulk_convergence {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {f : ℕ → E 5 → ℝ} (reg : ∀ n, ContDiff ℝ 1 (f n))
    (val : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict G)) atTop (𝓝 0))
    (grad : Tendsto (fun n => eLpNorm (gradient (f n)) 2 (volume.restrict G)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (A.measure : Measure (E 5))) atTop (𝓝 0) := by
  let μ := volume.restrict G
  let ν : Measure (E 5) := A.measure
  obtain ⟨C,_,trace⟩ := A.quadratic_trace ho hb
  have m {F : Type} [NormedAddCommGroup F] {g : E 5 → F} (c : Continuous g) : MemLp g 2 μ := by
    obtain ⟨M,est⟩ := hb.isCompact_closure.exists_bound_of_continuousOn c.continuousOn
    have : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict G from rfl,Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
    exact MemLp.of_bound c.aestronglyMeasurable M ((ae_restrict_mem ho.measurableSet).mono (fun x hx => est x (subset_closure hx)))
  have V := (squared_integral_tendsto_zero_iff (fun n => m (reg n).continuous)).mpr val
  have J := (squared_integral_tendsto_zero_iff (fun n => m (cartesian_gradient_continuous (reg n)))).mpr grad
  apply (squared_integral_tendsto_zero_iff (fun n => A.continuous_memLp hb (reg n).continuous 2)).mp
  apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) _ (by simpa only [mul_zero,add_zero] using J.add (V.const_mul (C*(1+(1:ℝ)⁻¹))))
  intro n
  simpa only [Real.norm_eq_abs,sq_abs,one_mul] using trace (reg n) zero_lt_one

/-- Smooth ambient functions with classical exterior harmonic profiles
have dense traces on every wall of a bounded smooth conductor. The
approximants solve the actual vacuum equation on all its components. -/
theorem ConductorWallArea.harmonic_trace_density {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {F : E 5 → ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ b : ℕ → E 5 → ℝ, (∀ n, ContDiff ℝ ∞ (b n) ∧ VacuumHarmonicExtension (closure G)ᶜ (b n) (b n)) ∧
      Tendsto (fun n => eLpNorm (fun x => b n x-F x) 2 (A.measure : Measure (E 5))) atTop (𝓝 0) := by
  obtain ⟨f,U,hoU,sub,agree⟩ := vacuum_compact_datum hb hF
  obtain ⟨X⟩ := vacuum_core_exhaustion_exists ho
  obtain ⟨v,L,h⟩ := X.extension_exists f
  obtain ⟨b,profiles,lim,der⟩ := h.smooth_approximation ho hb ho.measurableSet hb
  have matched := h.matches ho
  have data (x) (hx : x ∈ G) : f =ᶠ[𝓝 x] F := by
    filter_upwards [hoU.mem_nhds (sub (subset_closure hx))] with y hy using agree hy
  have eq₀ : (v : E 5 → ℝ) =ᵐ[volume.restrict G] F := matched.1.trans ((ae_restrict_mem ho.measurableSet).mono (fun x hx => (data x hx).eq_of_nhds))
  have eq₁ : (L : E 5 → E 5) =ᵐ[volume.restrict G] gradient F := matched.2.trans ((ae_restrict_mem ho.measurableSet).mono (fun x hx =>
    (InnerProductSpace.toDual ℝ (E 5)).injective (by rw [cartesian_gradient_dual,cartesian_gradient_dual,(data x hx).fderiv_eq])))
  have regular (n : ℕ) : ContDiff ℝ 1 (fun x => b n x-F x) := ((profiles n).1.of_le (by simp)).sub hF
  refine ⟨b,profiles,A.trace_from_bulk_convergence ho hb regular ?_ ?_⟩
  · exact lim.congr (fun n => eLpNorm_congr_ae (eq₀.mono (fun x e => congrArg (b n x-·) e)))
  · have restrict : Tendsto (fun n => eLpNorm (fun x => gradient (b n) x-L x) 2 (volume.restrict G)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞))) der (fun _ => bot_le)
        (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
    apply restrict.congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [eq₁] with x ex
    rw [ex]
    apply (InnerProductSpace.toDual ℝ (E 5)).injective
    rw [map_sub,cartesian_gradient_dual,cartesian_gradient_dual,cartesian_gradient_dual,
      fderiv_fun_sub ((profiles n).1.differentiable (by simp) x) (hF.differentiable (by decide) x)]

end Cowling
