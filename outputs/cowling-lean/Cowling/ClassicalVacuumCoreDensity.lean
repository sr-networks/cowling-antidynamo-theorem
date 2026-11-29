module

public import Cowling.ClassicalVacuumCoreBounds
public import Cowling.ClassicalCavityCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- Restricting the limiting gradient to the physical vacuum gives a linear
functional of compact tests. Its value is the flux into the vacuum. -/
def vacuumExteriorFunctional (G : Set (E 5)) (L : VacuumGradient) : VacuumEnergyTest ⊤ →ₗ[ℝ] ℝ := by
  let D := (closure G)ᶜ
  let W := ((Lp.memLp L).indicator (show NullMeasurableSet D (volume : Measure (E 5)) from isClosed_closure.isOpen_compl.measurableSet.nullMeasurableSet)).toLp (D.indicator (L : E 5 → E 5))
  exact -((innerSL ℝ W).toLinearMap.comp vacuumTestGradient)

theorem vacuum_exterior_functional_apply (G : Set (E 5)) (L : VacuumGradient) (g : VacuumEnergyTest ⊤) :
    vacuumExteriorFunctional G L g = -(∫ x in (closure G)ᶜ, inner ℝ (L x) (gradient g x)) := by
  let D := (closure G)ᶜ
  have mD : MeasurableSet D := isClosed_closure.isOpen_compl.measurableSet
  let m := (Lp.memLp L).indicator mD.nullMeasurableSet
  let W := m.toLp (D.indicator (L : E 5 → E 5))
  change -(inner ℝ W (vacuumTestGradient g)) = _
  rw [L2.inner_def,←integral_indicator mD]
  congr 1
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp,vacuum_test_gradient_ae g] with x hw hg
  change W x = _ at hw
  rw [hw,hg]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,inner_zero_left]

/-- The surface measure gives a square-integrable trace for every compact
continuously differentiable datum. -/
def ConductorWallArea.testTrace {G : Set (E 5)} {hw : Weak.SmoothBoundary G} (A : ConductorWallArea G hw)
    (hb : Bornology.IsBounded G) : VacuumEnergyTest ⊤ →ₗ[ℝ] Lp ℝ 2 (A.measure : Measure (E 5)) where
  toFun g := (A.continuous_memLp hb g.continuous 2).toLp (g : E 5 → ℝ)
  map_add' f g := Lp.ext (by
    filter_upwards [(A.continuous_memLp hb (f+g).continuous 2).coeFn_toLp,
      Lp.coeFn_add ((A.continuous_memLp hb f.continuous 2).toLp _) ((A.continuous_memLp hb g.continuous 2).toLp _),
      (A.continuous_memLp hb f.continuous 2).coeFn_toLp,(A.continuous_memLp hb g.continuous 2).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.add_apply,h₃,h₄]; rfl)
  map_smul' c f := Lp.ext (by
    filter_upwards [(A.continuous_memLp hb (c • f).continuous 2).coeFn_toLp,
      Lp.coeFn_smul c ((A.continuous_memLp hb f.continuous 2).toLp _),(A.continuous_memLp hb f.continuous 2).coeFn_toLp] with x h₁ h₂ h₃
    change _ = (c • (A.continuous_memLp hb f.continuous 2).toLp _) x
    rw [h₁,h₂,Pi.smul_apply,h₃]; rfl)

/-- The physical wall flux of a compact twice continuously differentiable
datum has a square-integrable density with respect to surface area. -/
theorem VacuumCoreExhaustion.Extension.normal_density {G : Set (E 5)} {hw : Weak.SmoothBoundary G}
    {X : VacuumCoreExhaustion G} {f v L} (h : X.Extension f v L) (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (reg : ContDiff ℝ 2 (f : E 5 → ℝ)) :
    ∃ N : Lp ℝ 2 (A.measure : Measure (E 5)), ∀ g : VacuumEnergyTest ⊤,
      vacuumCoreFlux G L f g = ∫ x, g x*N x ∂(A.measure : Measure (E 5)) := by
  let ν : Measure (E 5) := A.measure
  let K := tsupport (f : E 5 → ℝ)
  let T := A.testTrace hb
  let F := vacuumExteriorFunctional G L
  obtain ⟨C,hC,estimate⟩ := A.core_flux_integral_bound ho hb hn f.hasCompactSupport
  have nreg := (reg.continuous_fderiv (by decide)).clm_apply A.normal_continuous
  have dreg : Continuous (laplacian f) := continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt reg.contDiffAt)
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn nreg.continuousOn
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuousOn dreg.continuousOn
  let c := max 0 B+C*max 0 M
  have cp : 0 ≤ c := add_nonneg (le_max_left ..) (mul_nonneg (zero_le_one.trans hC) (le_max_left ..))
  have bound (g : VacuumEnergyTest ⊤) : |vacuumCoreFlux G L f g| ≤ c*∫ x, |g x| ∂ν := by
    apply estimate h reg (fun x _ hx => cartesian_laplacian_zero_off hx) (le_max_left 0 M) _ _ g
    · intro x hx
      exact (hB x (frontier_subset_closure hx)).trans (le_max_right ..)
    · intro x hx
      exact (hM x hx.1).trans (le_max_right ..)
  let o : E 5 → ℝ := fun _ => 1
  let one := (A.continuous_memLp hb (continuous_const (y := (1:ℝ))) 2).toLp o
  have repr (g : VacuumEnergyTest ⊤) : F g = vacuumCoreFlux G L f g :=
    (vacuum_exterior_functional_apply G L g).trans (h.flux_eq_exterior ho hw g).symm
  have trace (g : VacuumEnergyTest ⊤) : T g =ᵐ[ν] (g : E 5 → ℝ) := (A.continuous_memLp hb g.continuous 2).coeFn_toLp
  have leI (g : VacuumEnergyTest ⊤) : (∫ x, |g x| ∂ν) ≤ ‖one‖*‖T g‖ := by
    let a := (A.continuous_memLp hb g.continuous.abs 2).toLp (fun x => |g x|)
    have eq : inner ℝ one a = ∫ x, |g x| ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(A.continuous_memLp hb (continuous_const (y := (1:ℝ))) 2).coeFn_toLp,
        (A.continuous_memLp hb g.continuous.abs 2).coeFn_toLp] with x h₁ h₂
      change one x = 1 at h₁
      change a x = |g x| at h₂
      rw [h₁,h₂,Real.inner_apply,one_mul]
    have norm : ‖a‖ = ‖T g‖ := by
      change ‖(A.continuous_memLp hb g.continuous.abs 2).toLp _‖ = ‖(A.continuous_memLp hb g.continuous 2).toLp _‖
      rw [Lp.norm_toLp,Lp.norm_toLp]
      congr 1
      exact eLpNorm_congr_norm_ae g.continuous.abs.aestronglyMeasurable g.continuous.aestronglyMeasurable (ae_of_all _ (fun x => by simp [Real.norm_eq_abs]))
    rw [←eq,←norm]
    exact real_inner_le_norm ..
  obtain ⟨N,_,rep⟩ := cavity_hilbert_representation T F (mul_nonneg cp (norm_nonneg one)) (fun g => by
    rw [repr,mul_assoc]
    exact (bound g).trans (mul_le_mul_of_nonneg_left (leI g) cp))
  refine ⟨N,fun g => ?_⟩
  rw [←repr,←rep,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trace g] with x hx
  rw [hx,Real.inner_apply,mul_comm]

end Cowling
