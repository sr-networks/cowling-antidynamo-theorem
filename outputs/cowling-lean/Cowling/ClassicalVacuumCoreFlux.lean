module

public import Cowling.ClassicalVacuumCoreLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- This pairing subtracts the whole-space Dirichlet energy pairing from
its prescribed conductor contribution. Its sign uses the normal pointing
from the conductor into each connected component of the vacuum. -/
def vacuumCoreFlux (G : Set (E 5)) (L : VacuumGradient) (f g : VacuumEnergyTest ⊤) : ℝ :=
  (∫ x in G, inner ℝ (vacuumTestGradient f x) (vacuumTestGradient g x))-inner ℝ L (vacuumTestGradient g)

/-- The exterior flux is symmetric in the two sets of boundary data. -/
theorem VacuumCoreExhaustion.Extension.flux_symmetric {G : Set (E 5)} {X : VacuumCoreExhaustion G}
    {f v L g w M} (h : X.Extension f v L) (k : X.Extension g w M) :
    vacuumCoreFlux G L f g = vacuumCoreFlux G M g f := by
  rw [vacuumCoreFlux,vacuumCoreFlux,h.pair_gradient k,k.pair_gradient h,real_inner_comm L M]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun _ => real_inner_comm ..))

/-- On a smooth conductor the core construction gives the same exterior
flux as integration of the limiting gradient over the physical vacuum. -/
theorem VacuumCoreExhaustion.Extension.flux_eq_exterior {G : Set (E 5)} {X : VacuumCoreExhaustion G}
    {f v L} (h : X.Extension f v L) (ho : IsOpen G) (hw : SmoothBoundary G) (g : VacuumEnergyTest ⊤) :
    vacuumCoreFlux G L f g = -(∫ x in (closure G)ᶜ, inner ℝ (L x) (gradient g x)) := by
  have wall : ∀ᵐ x ∂(volume : Measure (E 5)), x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero ho hw
  have sets : Gᶜ =ᵐ[(volume : Measure (E 5))] (closure G)ᶜ := by
    filter_upwards [wall] with x hx
    exact propext ⟨fun hg hcl => hx (ho.frontier_eq.symm ▸ ⟨hcl,hg⟩),fun hc hg => hc (subset_closure hg)⟩
  have split := integral_add_compl ho.measurableSet (L2.integrable_inner (𝕜 := ℝ) L (vacuumTestGradient g))
  rw [setIntegral_congr_set sets,←L2.inner_def] at split
  have data : (∫ x in G, inner ℝ (vacuumTestGradient f x) (vacuumTestGradient g x)) =
      ∫ x in G, inner ℝ (L x) (vacuumTestGradient g x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := G) (vacuum_test_gradient_ae f),(h.matches ho).2] with x h₁ h₂
    rw [h₁,h₂]
  have test : (∫ x in (closure G)ᶜ, inner ℝ (L x) (vacuumTestGradient g x)) =
      ∫ x in (closure G)ᶜ, inner ℝ (L x) (gradient g x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := (closure G)ᶜ) (vacuum_test_gradient_ae g)] with x hx
    rw [hx]
  rw [vacuumCoreFlux,data,←test]
  linarith only [split]

/-- A continuously differentiable function fixing zero acts on compact
Dirichlet data by scalar composition. -/
def vacuumCompose (f : VacuumEnergyTest ⊤) (τ : ℝ → ℝ) (reg : ContDiff ℝ 1 τ) (h₀ : τ 0 = 0) : VacuumEnergyTest ⊤ :=
  ⟨τ ∘ f,reg.comp f.contDiff,f.hasCompactSupport.comp_left h₀,subset_univ _⟩

theorem vacuum_compose_gradient {f : VacuumEnergyTest ⊤} {τ : ℝ → ℝ} {reg : ContDiff ℝ 1 τ} {h₀ : τ 0 = 0}
    (x : E 5) : gradient (vacuumCompose f τ reg h₀) x = deriv τ (f x) • gradient f x := by
  ext i
  change fderiv ℝ (τ ∘ f) x _ = deriv τ (f x)*(fderiv ℝ (f : E 5 → ℝ) x _)
  rw [(((reg.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt x (f.contDiff.differentiable (by decide) x).hasFDerivAt).fderiv,smul_apply,smul_eq_mul]

/-- Testing a variational harmonic replacement by an increasing scalar
contraction gives a nonpositive exterior normal flux. Compactly supported
variations justify the nonlinear test on each exhausting domain. -/
theorem VacuumEnergyExtension.contraction_flux {D f u J} (h : VacuumEnergyExtension D f u J)
    {τ : ℝ → ℝ} (reg : ContDiff ℝ 1 τ) (h₀ : τ 0 = 0) (pos : ∀ s, 0 ≤ deriv τ s) (cap : ∀ s, |deriv τ s| ≤ 1) :
    vacuumCoreFlux (D : Set (E 5))ᶜ J f (vacuumCompose f τ reg h₀) ≤ 0 := by
  obtain ⟨φ,_,hg⟩ := h.approximation
  let P (n : ℕ) : VacuumEnergyTest ⊤ := ⟨φ n,(φ n).contDiff,(φ n).hasCompactSupport,subset_univ _⟩
  let F (n : ℕ) := f-P n
  let g := vacuumCompose f τ reg h₀
  let B (n : ℕ) := vacuumCompose (F n) τ reg h₀
  have grad (n) : vacuumTestGradient (F n) = vacuumTestGradient f-vacuumTestGradient (φ n) := map_sub ..
  have lim : Tendsto (fun n => vacuumTestGradient (F n)) atTop (𝓝 J) := by
    simpa only [grad,sub_sub_cancel] using (tendsto_const_nhds (x := vacuumTestGradient f)).sub hg
  have near (n : ℕ) {x : E 5} (hx : x ∉ D) : (F n : E 5 → ℝ) =ᶠ[𝓝 x] f := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hu => hx ((φ n).tsupport_subset hu))] with y hy
    change f y-φ n y = f y
    rw [show φ n y = 0 from hy,sub_zero]
  have bnear (n : ℕ) {x : E 5} (hx : x ∉ D) : (B n : E 5 → ℝ) =ᶠ[𝓝 x] g :=
    (near n hx).mono (fun y e => congrArg τ e)
  have sym (n : ℕ) : inner ℝ J (vacuumTestGradient (B n)) = inner ℝ J (vacuumTestGradient g) := by
    let w := B n-g
    have sup : tsupport (w : E 5 → ℝ) ⊆ D := by
      intro x hx
      by_contra hd
      exact (notMem_tsupport_iff_eventuallyEq.mpr ((bnear n hd).mono (fun y e => sub_eq_zero.mpr e))) hx
    let ψ : VacuumEnergyTest D := ⟨w,w.contDiff,w.hasCompactSupport,sup⟩
    have eq : vacuumTestGradient ψ = vacuumTestGradient (B n)-vacuumTestGradient g := by
      change vacuumTestGradient (B n-g) = _
      rw [map_sub]
    have test := h.harmonic ψ
    rwa [eq,inner_sub_right,sub_eq_zero] at test
  have jac (n : ℕ) : ‖vacuumTestGradient (B n)‖ ≤ ‖vacuumTestGradient (F n)‖ := by
    obtain ⟨b,eq,hn⟩ := vacuum_contract_gradient (F n) reg h₀ cap
    have same : b = B n := DFunLike.ext _ _ (fun x => congrFun eq x)
    rwa [←same]
  let K := (D : Set (E 5))ᶜ
  let I := ∫ x in K, inner ℝ (vacuumTestGradient f x) (vacuumTestGradient g x)
  have lower (n : ℕ) : I ≤ inner ℝ (vacuumTestGradient (F n)) (vacuumTestGradient (B n)) := by
    rw [L2.inner_def]
    have NN : ∀ᵐ x ∂volume, 0 ≤ inner ℝ (vacuumTestGradient (F n) x) (vacuumTestGradient (B n) x) := by
      filter_upwards [vacuum_test_gradient_ae (F n),vacuum_test_gradient_ae (B n)] with x hF hB
      change vacuumTestGradient (B n) x = gradient (vacuumCompose (F n) τ reg h₀) x at hB
      rw [hF,hB,vacuum_compose_gradient,real_inner_smul_right,real_inner_self_eq_norm_sq]
      exact mul_nonneg (pos _) (sq_nonneg _)
    apply le_trans (le_of_eq ?_) (setIntegral_le_integral (s := K) (L2.integrable_inner (𝕜 := ℝ) (vacuumTestGradient (F n)) (vacuumTestGradient (B n))) NN)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (D.isOpen.measurableSet.compl),
      ae_restrict_of_ae (s := K) (vacuum_test_gradient_ae f), ae_restrict_of_ae (s := K) (vacuum_test_gradient_ae g),
      ae_restrict_of_ae (s := K) (vacuum_test_gradient_ae (F n)), ae_restrict_of_ae (s := K) (vacuum_test_gradient_ae (B n))] with x hx hf hg hF hB
    have same {a b : E 5 → ℝ} (eq : a =ᶠ[𝓝 x] b) : gradient a x = gradient b x :=
      (InnerProductSpace.toDual ℝ (E 5)).injective (by rw [cartesian_gradient_dual,cartesian_gradient_dual,eq.fderiv_eq])
    rw [hf,hg,hF,hB,same (near n hx),same (bnear n hx)]
  have bound (n : ℕ) : I ≤ inner ℝ J (vacuumTestGradient g)+‖vacuumTestGradient (F n)-J‖*‖vacuumTestGradient (F n)‖ := by
    have c := (real_inner_le_norm (vacuumTestGradient (F n)-J) (vacuumTestGradient (B n))).trans
      (mul_le_mul_of_nonneg_left (jac n) (norm_nonneg _))
    rw [inner_sub_left,sym] at c
    linarith only [c,lower n]
  have lim₀ := (tendsto_iff_norm_sub_tendsto_zero.mp lim).mul lim.norm
  have last := (tendsto_const_nhds (x := inner ℝ J (vacuumTestGradient g))).add lim₀
  simp only [zero_mul,add_zero] at last
  exact sub_nonpos.mpr (ge_of_tendsto last (Eventually.of_forall bound))

/-- The sign of the nonlinear normal flux passes to the full physical
boundary as the compact Dirichlet regions increase to the conductor. -/
theorem VacuumCoreExhaustion.Extension.contraction_flux {G : Set (E 5)} {X : VacuumCoreExhaustion G}
    {f v L} (h : X.Extension f v L) {τ : ℝ → ℝ} (reg : ContDiff ℝ 1 τ) (h₀ : τ 0 = 0)
    (pos : ∀ s, 0 ≤ deriv τ s) (cap : ∀ s, |deriv τ s| ≤ 1) :
    vacuumCoreFlux G L f (vacuumCompose f τ reg h₀) ≤ 0 := by
  obtain ⟨u,J,ext,_,lim⟩ := h.convergence
  let g := vacuumCompose f τ reg h₀
  have sets : ⋃ n, X.core n = G := Subset.antisymm (iUnion_subset X.inside) (fun x hx => mem_iUnion.mpr (X.cover x hx))
  have loc := tendsto_setIntegral_of_monotone (fun n => (X.compact n).measurableSet) X.monotone
    (s := X.core) (L2.integrable_inner (𝕜 := ℝ) (vacuumTestGradient f) (vacuumTestGradient g)).integrableOn
  rw [sets] at loc
  apply le_of_tendsto (loc.sub (lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := vacuumTestGradient g)))) (Eventually.of_forall _)
  intro n
  have e := (ext n).contraction_flux reg h₀ pos cap
  change vacuumCoreFlux (X.core n)ᶜᶜ (J n) f g ≤ 0 at e
  simpa only [compl_compl,vacuumCoreFlux] using e

end Cowling
