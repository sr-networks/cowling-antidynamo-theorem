module

public import Cowling.ClassicalVacuumCoreBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- A Green identity on smooth vacuum harmonic tests determines the flux for
every variational test. The surface and volume limits keep the signed source. -/
theorem VacuumCoreExhaustion.Extension.flux_from_smooth_green {G K : Set (E 5)} {hw : SmoothBoundary G}
    {X : VacuumCoreExhaustion G} {g v L} (h : X.Extension g v L) (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hK : IsCompact K)
    (f : VacuumEnergyTest ⊤) {C R : E 5 → ℝ} (hC : Continuous C) (hR : Continuous R)
    (green : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → VacuumHarmonicExtension (closure G)ᶜ b b →
      (∫ x, b x*C x ∂(A.measure : Measure (E 5)))-(∫ x, f x*fderiv ℝ b x (A.normal x) ∂(A.measure : Measure (E 5))) =
      ∫ x in K ∩ (closure G)ᶜ, b x*R x) :
    (∫ x, g x*C x ∂(A.measure : Measure (E 5)))-vacuumCoreFlux G L g f =
      ∫ x in K ∩ (closure G)ᶜ, v x*R x := by
  let T := K ∩ (closure G)ᶜ
  let μ := volume.restrict T
  let ν : Measure (E 5) := A.measure
  have mT : MeasurableSet T := hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := hK.isBounded.subset inter_subset_left
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict T from rfl,Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  obtain ⟨b,reg,face,bulk,grad⟩ := h.boundary_approximation A ho hb mT bT
  have flux := h.normal_pair_limit A ho hb reg grad f
  have tr := integral_mul_of_square_convergence (fun n => A.continuous_memLp hb (reg n).1.continuous _)
    (A.continuous_memLp hb g.continuous _) (A.continuous_memLp hb hC _) face
  have p2 : (2:ℝ≥0∞) ≤ VacuumPotentialExponent := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  have vol := integral_mul_of_square_convergence (fun n => bounded_set_memLp_of_continuous mT bT (reg n).1.continuous _)
    (show MemLp (v : E 5 → ℝ) 2 μ from ((Lp.memLp v).restrict T).mono_exponent p2)
    (bounded_set_memLp_of_continuous mT bT hR _) bulk
  apply tendsto_nhds_unique (tr.sub flux) (vol.congr _)
  intro n
  let H := (reg n).2.selfProfile (reg n).1
  have eq : (∫ x, f x*H.normalDerivative A ho hb x ∂ν) =
      ∫ x, f x*fderiv ℝ (b n) x (A.normal x) ∂ν := by
    apply integral_congr_ae (A.carried.mono _)
    intro x hx
    let y : ↥(frontier G) := ⟨x,hx⟩
    have hN := vacuum_normal_trace_unique ((H.normalDerivative_spec A ho hb).2 y)
      (vacuum_normal_trace_of_side ho hw y ((reg n).1.differentiable (by simp) _) (EventuallyEq.rfl (f := b n)))
    exact congrArg (f x*·) (hN.trans (congrArg (fderiv ℝ (b n) x) (A.normal_eq y).symm))
  change (∫ x in T, b n x*R x) = (∫ x, b n x*C x ∂ν)-(∫ x, f x*H.normalDerivative A ho hb x ∂ν)
  rw [eq]; exact (green _ (reg n).1 (reg n).2).symm

/-- The same fixed compact vacuum region and constant bound the flux error
for every conjugate exponent used by the current iteration. -/
theorem ConductorWallArea.flux_bound_from_smooth_green {G K : Set (E 5)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {X : VacuumCoreExhaustion G} {f v L}, X.Extension f v L →
      ∀ {C R : E 5 → ℝ}, Continuous C → Continuous R →
      (∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → VacuumHarmonicExtension (closure G)ᶜ b b →
        (∫ x, b x*C x ∂(A.measure : Measure (E 5)))-(∫ x, f x*fderiv ℝ b x (A.normal x) ∂(A.measure : Measure (E 5))) =
        ∫ x in K ∩ (closure G)ᶜ, b x*R x) →
      ∀ {p q : ℝ}, 2 ≤ p → p.HolderConjugate q → ∀ g : VacuumEnergyTest ⊤,
        |(∫ x, g x*C x ∂(A.measure : Measure (E 5)))-vacuumCoreFlux G L f g| ≤
          M*(∫ x, |g x|^q ∂(A.measure : Measure (E 5)))^(1/q)*(∫ x in K ∩ (closure G)ᶜ, |R x|^p)^(1/p) := by
  obtain ⟨M,hM,mass⟩ := A.weak_harmonic_power_mass ho hb hn hK
  refine ⟨M,hM,?_⟩
  intro X f v L h C R hC hR green p q hp hpq g
  obtain ⟨u,J,test⟩ := X.extension_exists g
  let T := K ∩ (closure G)ᶜ
  let μ := volume.restrict T
  have mT : MeasurableSet T := hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := hK.isBounded.subset inter_subset_left
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict T from rfl,Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  have h₂ : q ≤ 2 := by rw [hpq.conjugate_eq,div_le_iff₀ hpq.sub_one_pos]; linarith only [hp]
  have q2 : ENNReal.ofReal q ≤ 2 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h₂
  have p2 : (2:ℝ≥0∞) ≤ VacuumPotentialExponent := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  have mu : MemLp (u : E 5 → ℝ) (ENNReal.ofReal q) μ := ((Lp.memLp u).restrict T).mono_exponent (q2.trans p2)
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq.symm
    (f := fun x => |u x|) (g := fun x => |R x|) (ae_of_all _ (fun _ => abs_nonneg _))
    (ae_of_all _ (fun _ => abs_nonneg _)) (by simpa only [Real.norm_eq_abs] using mu.norm)
    (bounded_set_memLp_of_continuous mT bT hR.abs _)
  rw [h.flux_symmetric test,test.flux_from_smooth_green A ho hb hK f hC hR green]
  calc
    _ ≤ ∫ x in T, |u x| * |R x| := by
      simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm (μ := μ) (fun x => u x*R x)
    _ ≤ _ := hi.trans (mul_le_mul_of_nonneg_right (mass test hpq.symm.lt.le h₂)
      (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))

end Cowling
