module

public import Cowling.ClassicalPowerInequality
public import Cowling.ClassicalWallTraceInequality

public import Cowling.ClassicalVariationalTestWork

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The quadratic trace inequality also applies to scalars that have a classical
representative locally at each point of the closed conductor. Only the conductor
energy and its conductor-side boundary values occur in this form. -/
theorem ConductorWallArea.local_quadratic_trace {n : ℕ} {G : Set (E n)} {wall : SmoothBoundary G}
    (A : ConductorWallArea G wall) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, (∀ x ∈ closure G, ContDiffAt ℝ 1 f x) → ∀ {σ : ℝ}, 0 < σ →
      (∫ x, (f x)^2 ∂(A.measure : Measure (E n))) ≤
        σ*(∫ x in G, ‖gradient f x‖^2)+C*(1+σ⁻¹)*(∫ x in G, (f x)^2) := by
  obtain ⟨C,hC,trace⟩ := A.quadratic_trace ho hb
  refine ⟨C,hC,?_⟩
  intro f hf σ hσ
  obtain ⟨v,hv,he⟩ := compact_smooth_side_representative (S := univ) hb.isCompact_closure
    (fun x hx => (show SmoothSideAt 1 f univ x from ⟨f,hf x hx,EventuallyEq.rfl⟩))
  have ev (x : E n) (hx : x ∈ closure G) : v =ᶠ[𝓝 x] f := by simpa only [nhdsWithin_univ] using he x hx
  have val (x : E n) (hx : x ∈ closure G) : (v x)^2 = (f x)^2 := congrArg (· ^ (2:ℕ)) (ev x hx).eq_of_nhds
  have grad (x : E n) (hx : x ∈ G) : gradient v x = gradient f x :=
    (InnerProductSpace.toDual ℝ (E n)).injective (by
      rw [cartesian_gradient_dual,cartesian_gradient_dual,(ev x (subset_closure hx)).fderiv_eq])
  have h := trace hv hσ
  rw [integral_congr_ae (A.carried.mono (fun x hx => val x (frontier_subset_closure hx))),
    setIntegral_congr_fun ho.measurableSet (fun x hx => congrArg (fun q : E n => ‖q‖^2) (grad x hx)),
    setIntegral_congr_fun ho.measurableSet (fun x hx => val x (subset_closure hx))] at h
  exact h

/-- The fixed quadratic trace inequality absorbs the wall energy on each
conductor slice. Its constant is uniform in the slice and the power. -/
theorem PhysicalData.current_caccioppoli_from_power_bound (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    {T : ℝ → Prop} (slice : ∀ t, T t → d.InteriorCurrentSlice t)
    {B : ℝ} (hB : 0 < B) (pre : ∀ {t ε p : ℝ}, T t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let μ := volume.restrict d.conductor5
      let ν : Measure (E 5) := A.measure
      let E₀ (s : ℝ) := ∫ x, Φ (z s x) ∂μ
      let EΓ := ∫ x, Φ (z t x) ∂ν
      deriv E₀ t+η₀*(∫ x, ‖gradient U x‖^2 ∂μ) ≤ B*p^2*(E₀ t+EΓ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t ε p : ℝ}, T t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let E₀ (s : ℝ) := ∫ x in d.conductor5, Φ (z s x)
      deriv E₀ t+(η₀/2)*(∫ x in d.conductor5, ‖gradient U x‖^2) ≤ C*p^4*E₀ t := by
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨T,hT,trace⟩ := A.local_quadratic_trace hG.1 hG.2
  let C := B*(1+T)+2*T*B^2/η₀
  have hη := hc.eta0_pos
  refine ⟨C,add_pos_of_pos_of_nonneg (mul_pos hB (by linarith)) (by positivity),?_⟩
  intro t ε p ht hε hp z Φ U E₀
  have hr := slice t ht
  have hp0 : 0 < p := by linarith
  let L := B*p^2
  let σ := η₀/(2*L)
  let J := ∫ x in d.conductor5, ‖gradient U x‖^2
  let EΓ := ∫ x, Φ (z t x) ∂(A.measure : Measure (E 5))
  have hL : 0 < L := mul_pos hB (sq_pos_of_pos hp0)
  have hs : 0 < σ := div_pos hη (by positivity)
  have hpow (x : E 5) : (U x)^2 = Φ (z t x) := by
    dsimp only [U,Φ,Function.comp_apply,moserPower]
    rw [←Real.rpow_two (((z t x)^2+ε^2)^((p/2)/2)),←Real.rpow_mul (add_nonneg (sq_nonneg _) (sq_nonneg ε))]
    congr 1
    ring
  have hu (x : E 5) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 1 U x :=
    ((moser_power_smooth hε (p/2)).of_le (by simp) : ContDiff ℝ 1 _).contDiffAt.comp x
      (cartesian_laplacian_c1_at ((hr.spatial x hx).of_le (by decide)))
  have hw := trace hu hs
  simp only [hpow] at hw
  change EΓ ≤ σ*J + T*(1+σ⁻¹)*E₀ t at hw
  have h := pre ht hε hp
  change deriv E₀ t+η₀*J ≤ L*(E₀ t+EΓ) at h
  have he0 : 0 ≤ E₀ t := integral_nonneg (fun _ => Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
  have hsig : L*σ = η₀/2 := by dsimp only [σ]; field_simp
  have hsig' : σ⁻¹ = 2*L/η₀ := by simp [σ,div_eq_mul_inv,mul_comm]
  have hout : deriv E₀ t+(η₀/2)*J ≤ (L*(1+T)+2*T*L^2/η₀)*E₀ t := by
    have hh := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hL.le)
    rw [hsig'] at hh
    have eq : L*(E₀ t+(σ*J+T*(1+(2*L)/η₀)*E₀ t)) =
        (η₀/2)*J+(L*(1+T)+2*T*L^2/η₀)*E₀ t := by
      calc _ = (L*σ)*J+(L*(1+T)+2*T*L^2/η₀)*E₀ t := by ring
           _ = _ := by rw [hsig]
    rw [eq] at hh
    linarith only [hh]
  have pp : p^2 ≤ p^4 := by
    have hh : 1 ≤ p^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hp]
    nlinarith only [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hh)]
  have hcoef : L*(1+T)+2*T*L^2/η₀ ≤ C*p^4 := by
    calc _ = (B*(1+T))*p^2+(2*T*B^2/η₀)*p^4 := by dsimp only [L]; ring
         _ ≤ (B*(1+T))*p^4+(2*T*B^2/η₀)*p^4 := add_le_add (mul_le_mul_of_nonneg_left pp (mul_nonneg hB.le (by linarith))) le_rfl
         _ = _ := by dsimp only [C]; ring
  exact hout.trans (mul_le_mul_of_nonneg_right hcoef he0)

/-- Absorbing the entire wall energy gives a differential Caccioppoli estimate for
the actual current. Its factor grows at most as the fourth power of the exponent
and is independent of the time slice and the positive regularization. -/
theorem PhysicalData.poloidal_current_caccioppoli_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t ε p : ℝ}, d.CurrentSliceRegularity t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let E₀ (s : ℝ) := ∫ x in d.conductor5, Φ (z s x)
      deriv E₀ t+(η₀/2)*(∫ x in d.conductor5, ‖gradient U x‖^2) ≤ C*p^4*E₀ t := by
  obtain ⟨B,hB,pre⟩ := d.poloidal_power_energy_from_equations geo A hc hm htr hi he hv
  exact d.current_caccioppoli_from_power_bound geo A hc (T := d.CurrentSliceRegularity)
    (fun _ h => h.interiorSlice) hB pre

/-- The estimate also applies when explicit classical wall profiles are supplied. -/
theorem PhysicalData.poloidal_current_caccioppoli_from_harmonic_tests (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t ε p : ℝ}, d.CurrentSliceRegularity t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let E₀ (s : ℝ) := ∫ x in d.conductor5, Φ (z s x)
      ∀ (_Hη : ClassicalDirichletProfile d.conductor5 (d.eta t))
        (_Hz : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*z t x))
        (_HΦ : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*Φ (z t x))),
        deriv E₀ t+(η₀/2)*(∫ x in d.conductor5, ‖gradient U x‖^2) ≤ C*p^4*E₀ t := by
  obtain ⟨C,hC,estimate⟩ := d.poloidal_current_caccioppoli_from_equations geo A hc hm htr hi he hv
  refine ⟨C,hC,?_⟩
  intro t ε p hr hε hp z Φ U E₀ _ _ _
  exact estimate hr hε hp

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_current_caccioppoli (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_current_caccioppoli_from_harmonic_tests d geo A) :=
  @PhysicalData.poloidal_current_caccioppoli_from_harmonic_tests d geo A

end Cowling
