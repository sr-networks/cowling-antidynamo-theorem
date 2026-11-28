module

public import Cowling.WeakFrozenDiffusion
public import Cowling.WeakApproximationDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Every admissible physical diffusivity is an almost-everywhere limit of
stationary spatial profiles selected on time grids. The velocities are identical
at every point, and the ellipticity and weak spatial gradient bounds are preserved. -/
theorem admissible_grid_diffusivity_approximation {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L) :
    ∃ d : ℕ → Coefficients, (∀ n, Admissible G (d n) a M L) ∧
      (∀ n, PiecewiseSeparableDiffusivity G (d n) a) ∧ (∀ n, (d n).velocity = c.velocity) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
        Tendsto (fun n => (d n).eta (t,x)) atTop (𝓝 (c.eta (t,x))) := by
  let m := volume.restrict (Ici (0:ℝ))
  let ν : Measure (E 3) := volume.restrict G
  obtain ⟨μ,hfinite,hmμ,hμm⟩ := exists_isFiniteMeasure_absolutelyContinuous m
  let : IsFiniteMeasure μ := hfinite
  let : IsFiniteMeasure ν := ⟨by change volume.restrict G univ < ⊤; rw [Measure.restrict_apply_univ]; exact geo.bounded.measure_lt_top⟩
  have hprofiles := admissible_diffusion_profiles geo ha hM hL hc
  have : NeZero m := ⟨by
    intro he
    have hu := congrArg (fun u : Measure ℝ => u univ) he
    simp [m] at hu⟩
  have hex : ∃ t, ∃ p : DiffusionProfile G a M L, p.physical =ᵐ[ν] fun x => c.eta (t,x) :=
    Filter.Eventually.exists (f := ae m) hprofiles
  let : Nonempty (DiffusionProfile G a M L) := ⟨hex.choose_spec.choose⟩
  obtain ⟨f,hf,hb,he⟩ := bounded_spacetime_diffusivity hM hc
  have hbound {z : ℝ × E 3} : ‖f z‖ ≤ M := by
    rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hb z.1 z.2).1)]
    exact (hb z.1 z.2).2
  have hfi : Integrable f (μ.prod ν) := (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ (fun _ => hbound))
  have hsl : ∀ᵐ t ∂μ, ∃ p : DiffusionProfile G a M L, p.physical =ᵐ[ν] fun x => f (t,x) := by
    apply hμm.ae_le
    filter_upwards [hprofiles,he] with t hp hf'
    obtain ⟨p,hp⟩ := hp
    exact ⟨p,hp.trans hf'.symm⟩
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := hμm.ae_le (ae_restrict_mem measurableSet_Ici)
  have hpb (p : DiffusionProfile G a M L) (x : E 3) : ‖p.physical x‖ ≤ M := by
    change ‖p.value (squareCoordinates x)‖ ≤ M
    rw [Real.norm_eq_abs,abs_of_pos (ha.trans_le (p.bounds _).1)]
    exact (p.bounds _).2
  obtain ⟨h,hh,k,hconv⟩ := approximate_time_profiles_ae hpos (fun p => p.measurable_physical) hpb hfi hsl
  refine ⟨fun n => c.withGridDiffusivity (h n) (k n),fun _ => grid_diffusivity_admissible hc _ _,
    fun n => grid_diffusivity_separable ha c (hh n) (k n),fun _ => rfl,?_⟩
  filter_upwards [hmμ.ae_le (Measure.ae_ae_of_ae_prod hconv),he] with t ht hfe
  filter_upwards [ht,hfe] with x hx heq
  exact heq ▸ hx

/-- Under the exact geometry, coefficient bounds and initial symmetry of Theorem 2,
the entire physical meridional magnetic energy decays exponentially. The estimate
holds for every nonnegative time and includes the exterior and all cavities. -/
theorem weak_meridional_energy_decay_general {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ t ≥ (0:ℝ),
        ‖meridionalProjection (B t)‖^2 ≤ C*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨C,σ,hC,hσ,hdec⟩ := weak_meridional_decay_of_coefficient_approximation geo ha hM hL
  refine ⟨C,σ,hC,hσ,?_⟩
  intro c hc B J sol hs
  obtain ⟨d,hd,hsep,hvel,hη⟩ := admissible_grid_diffusivity_approximation geo ha hM hL hc
  apply hdec hd hsep hc _ sol hs
  filter_upwards [hη] with t ht
  filter_upwards [ht] with x hx
  exact ⟨by simp only [hvel]; exact tendsto_const_nhds,hx⟩

end Cowling.Weak
