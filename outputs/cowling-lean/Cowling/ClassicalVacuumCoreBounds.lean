module

public import Cowling.ClassicalVacuumCoreGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- A bounded multiplier controls an integral pairing by the integral of
the absolute value of its other factor. -/
theorem abs_integral_mul_of_factor_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable a μ) (mb : AEStronglyMeasurable b μ) {B : ℝ} (hb : ∀ᵐ x ∂μ, |b x| ≤ B) :
    |∫ x, a x*b x ∂μ| ≤ B*∫ x, |a x| ∂μ := by
  have pair := ha.mul_bdd mb (by simpa only [Real.norm_eq_abs] using hb)
  rw [←integral_const_mul]
  apply le_trans (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun x => a x*b x))
  apply integral_mono_ae pair.abs (ha.abs.const_mul B)
  filter_upwards [hb] with x hx
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The variational flux of a compact smooth lift acts boundedly on
integrable wall data. The same geometry constant works at every time. -/
theorem ConductorWallArea.core_flux_integral_bound {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : VacuumCoreExhaustion G} {f v L}, X.Extension f v L →
      ContDiff ℝ 2 (f : E 5 → ℝ) → (∀ x ∈ (closure G)ᶜ, x ∉ K → laplacian f x = 0) →
      ∀ {B M : ℝ}, 0 ≤ M → (∀ x ∈ frontier G, |fderiv ℝ (f : E 5 → ℝ) x (A.normal x)| ≤ B) →
        (∀ x ∈ K ∩ (closure G)ᶜ, |laplacian f x| ≤ M) → ∀ g : VacuumEnergyTest ⊤,
        |vacuumCoreFlux G L f g| ≤ (B+C*M)*(∫ x, |g x| ∂(A.measure : Measure (E 5))) := by
  obtain ⟨C,hC,mass⟩ := A.weak_harmonic_power_mass ho hb hn hK
  refine ⟨C,hC,?_⟩
  intro X f v L h reg supp B M pos wall bulk g
  obtain ⟨u,J,k⟩ := X.extension_exists g
  let T := K ∩ (closure G)ᶜ
  let μ := volume.restrict T
  have mT : MeasurableSet T := hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := hK.isBounded.subset inter_subset_left
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict T from rfl,Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  have m := mass k (le_refl 1) (by norm_num)
  simp only [Real.rpow_one,div_one] at m
  have p1 : (1:ℝ≥0∞) ≤ VacuumPotentialExponent := Fact.out
  have iU : Integrable (u : E 5 → ℝ) μ := ((Lp.memLp u).restrict T).integrable p1
  have cΔ : Continuous (laplacian f) := continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt reg.contDiffAt)
  have b₁ := abs_integral_mul_of_factor_bound (A.integrable_continuous hb g.continuous)
    ((reg.continuous_fderiv (by decide)).clm_apply A.normal_continuous).aestronglyMeasurable (A.carried.mono wall)
  have b₂ := (abs_integral_mul_of_factor_bound iU cΔ.aestronglyMeasurable ((ae_restrict_mem mT).mono bulk)).trans
    (mul_le_mul_of_nonneg_left m pos)
  rw [h.flux_symmetric k,k.poisson_pair A ho hb hK f reg supp]
  exact (abs_add_le ..).trans ((add_le_add b₁ b₂).trans_eq (by ring))

/-- The boundary error in a Poisson lift is bounded by the source in its
physical volume norm and the test in its conjugate wall norm. Each test
has a variational extension on the whole vacuum. -/
theorem ConductorWallArea.core_poisson_pair_bound {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : VacuumCoreExhaustion G} {f v L}, X.Extension f v L →
      ContDiff ℝ 2 (f : E 5 → ℝ) → (∀ x ∈ (closure G)ᶜ, x ∉ K → laplacian f x = 0) →
      ∀ {p q : ℝ}, 2 ≤ p → p.HolderConjugate q → ∀ g : VacuumEnergyTest ⊤,
      |(∫ x, g x*fderiv ℝ (f : E 5 → ℝ) x (A.normal x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux G L f g| ≤
        C*(∫ x, |g x|^q ∂(A.measure : Measure (E 5)))^(1/q)*(∫ x in K ∩ (closure G)ᶜ, |laplacian f x|^p)^(1/p) := by
  obtain ⟨C,hC,mass⟩ := A.weak_harmonic_power_mass ho hb hn hK
  refine ⟨C,hC,?_⟩
  intro X f v L h reg supp p q hp hpq g
  obtain ⟨u,J,k⟩ := X.extension_exists g
  let T := K ∩ (closure G)ᶜ
  let μ := volume.restrict T
  have mT : MeasurableSet T := hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := hK.isBounded.subset inter_subset_left
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict T from rfl,Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  have h₂ : q ≤ 2 := by rw [hpq.conjugate_eq,div_le_iff₀ hpq.sub_one_pos]; linarith only [hp]
  have q2 : ENNReal.ofReal q ≤ 2 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h₂
  have p2 : (2:ℝ≥0∞) ≤ VacuumPotentialExponent := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  have mu : MemLp (u : E 5 → ℝ) (ENNReal.ofReal q) μ := ((Lp.memLp u).restrict T).mono_exponent (q2.trans p2)
  have cΔ : Continuous (laplacian f) := continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt reg.contDiffAt)
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq.symm
    (f := fun x => |u x|) (g := fun x => |laplacian f x|) (ae_of_all _ (fun _ => abs_nonneg _))
    (ae_of_all _ (fun _ => abs_nonneg _)) (by simpa only [Real.norm_eq_abs] using mu.norm)
    (bounded_set_memLp_of_continuous mT bT cΔ.abs _)
  rw [h.flux_symmetric k,k.poisson_pair A ho hb hK f reg supp,show ∀ a b : ℝ, a-(a+b) = -b from fun a b => by ring,abs_neg]
  calc
    _ ≤ ∫ x in T, |u x| * |laplacian f x| := by
      simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm (μ := μ) (fun x => u x*laplacian f x)
    _ ≤ _ := hi.trans (mul_le_mul_of_nonneg_right (mass k hpq.symm.lt.le h₂)
      (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))

end Cowling
