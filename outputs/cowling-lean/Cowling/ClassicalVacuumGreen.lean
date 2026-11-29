module

public import Cowling.ClassicalVacuumDirichlet
public import Cowling.ClassicalLiftedVolume

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Changing a compact lift by a variation supported strictly inside the
vacuum leaves the extension class unchanged. In particular the choice of
cutoff far from a bounded conductor is immaterial. -/
theorem VacuumEnergyExtension.change_lift {D f u J} (h : VacuumEnergyExtension D f u J)
    {g : VacuumEnergyTest ⊤} (hs : tsupport (g-f : VacuumEnergyTest ⊤) ⊆ D) :
    VacuumEnergyExtension D g u J := by
  let F := g-f
  let v : VacuumEnergyTest D := ⟨F,F.contDiff,F.hasCompactSupport,hs⟩
  have hv : vacuumTestValue v = vacuumTestValue g-vacuumTestValue f := by
    change vacuumTestValue (g-f) = _
    rw [map_sub]
  have hj : vacuumTestGradient v = vacuumTestGradient g-vacuumTestGradient f := by
    change vacuumTestGradient (g-f) = _
    rw [map_sub]
  obtain ⟨φ,hφ,hG⟩ := h.approximation
  refine ⟨⟨fun k => v+φ k,?_,?_⟩,h.harmonic⟩
  · simpa only [map_add,hv,sub_add_sub_cancel] using (tendsto_const_nhds (x := vacuumTestValue v)).add hφ
  · simpa only [map_add,hj,sub_add_sub_cancel] using (tendsto_const_nhds (x := vacuumTestGradient v)).add hG

/-- The exterior flux paired with a boundary datum is the negative Dirichlet
pairing against a lift of that datum. The sign uses the normal directed
from the conductor into the vacuum. -/
def vacuumEnergyFluxPair (D : TopologicalSpace.Opens (E 5)) (J : VacuumGradient)
    (g : VacuumEnergyTest ⊤) : ℝ :=
  -(∫ x in (D : Set (E 5)), inner ℝ (J x) (vacuumTestGradient g x))

/-- The vacuum Green identity replaces an arbitrary lift in the normal
flux pairing by its harmonic extension. The integral is over the vacuum
alone, including all bounded components and the unbounded exterior. -/
theorem vacuum_energy_green {D f g u v J K} (h : VacuumEnergyExtension D f u J)
    (k : VacuumEnergyExtension D g v K) :
    vacuumEnergyFluxPair D J g = -(∫ x in (D : Set (E 5)), inner ℝ (J x) (K x)) := by
  let w := vacuumTestGradient g-K
  have hort : inner ℝ J w = 0 := h.variations.2 w k.variations.1
  have hw : ∀ᵐ x ∂volume.restrict (D : Set (E 5))ᶜ, w x = 0 := by
    filter_upwards [ae_restrict_of_ae (s := (D : Set (E 5))ᶜ) (Lp.coeFn_sub (vacuumTestGradient g) K),
      ae_restrict_of_ae (s := (D : Set (E 5))ᶜ) (vacuum_test_gradient_ae g),k.matches_lift.2] with x he hg hk
    change (vacuumTestGradient g-K) x = 0
    rw [he,Pi.sub_apply,hg,hk,sub_self]
  have hrest : (∫ x in (D : Set (E 5)), inner ℝ (J x) (w x)) = 0 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero,←L2.inner_def]
    · exact hort
    · filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet.compl).mp hw] with x hx hxd
      rw [hx hxd,inner_zero_right]
  have hdiff : (∫ x in (D : Set (E 5)), inner ℝ (J x) (vacuumTestGradient g x))-
      (∫ x in (D : Set (E 5)), inner ℝ (J x) (K x)) = 0 := by
    rw [←integral_sub (L2.integrable_inner (𝕜 := ℝ) J (vacuumTestGradient g)).integrableOn
      (L2.integrable_inner (𝕜 := ℝ) J K).integrableOn,←hrest]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := (D : Set (E 5))) (Lp.coeFn_sub (vacuumTestGradient g) K)] with x he
    change _ = inner ℝ (J x) ((vacuumTestGradient g-K) x)
    rw [he,Pi.sub_apply,inner_sub_right]
  exact congrArg Neg.neg (sub_eq_zero.mp hdiff)

/-- The weak exterior Dirichlet-to-Neumann pairing is symmetric. -/
theorem vacuum_energy_flux_symmetric {D f g u v J K} (h : VacuumEnergyExtension D f u J)
    (k : VacuumEnergyExtension D g v K) : vacuumEnergyFluxPair D J g = vacuumEnergyFluxPair D K f := by
  rw [vacuum_energy_green h k,vacuum_energy_green k h]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun _ => real_inner_comm ..))

/-- The flux of a datum paired with itself equals the negative of its exterior
Dirichlet energy, so the pairing is nonpositive for every admissible lift. -/
theorem VacuumEnergyExtension.flux_energy {D f u J} (h : VacuumEnergyExtension D f u J) :
    vacuumEnergyFluxPair D J f = -(∫ x in (D : Set (E 5)), ‖J x‖^2) ∧ vacuumEnergyFluxPair D J f ≤ 0 := by
  have he := vacuum_energy_green h h
  simp only [real_inner_self_eq_norm_sq] at he
  exact ⟨he,he.trans_le (neg_nonpos.mpr (integral_nonneg (fun _ => sq_nonneg _)))⟩

/-- A globally continuously differentiable datum on a bounded conductor
admits a compact lift agreeing with it on an open neighborhood of the
entire conductor closure. -/
theorem vacuum_compact_datum {G : Set (E 5)} (hb : Bornology.IsBounded G) {f : E 5 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ (F : VacuumEnergyTest ⊤) (U : Set (E 5)), IsOpen U ∧ closure G ⊆ U ∧ EqOn F f U := by
  obtain ⟨R,hR,hbound⟩ := hb.closure.exists_pos_norm_le
  let β : ContDiffBump (0 : E 5) := ⟨R+1,R+2,by linarith,by linarith⟩
  let F : VacuumEnergyTest ⊤ := ⟨fun x => β x*f x,β.contDiff.mul hf,β.hasCompactSupport.mul_right,subset_univ _⟩
  refine ⟨F,ball 0 (R+1),isOpen_ball,fun x hx => ?_,fun x hx => ?_⟩
  · rw [mem_ball,dist_zero_right]
    linarith only [hbound x hx]
  · change β x*f x = f x
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]

/-- The time-dependent diffusivity has a variational harmonic extension at
every time and for every allowed conductor. Its gradient is a whole-space
distributional gradient and all vacuum components share the Dirichlet data. -/
theorem PhysicalData.variational_diffusivity_extension (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ K : ℝ} (hc : UniformSpatialBounds d η₀ η₁ K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (f : VacuumEnergyTest ⊤) (U : Set (E 5)) (u : VacuumPotential) (J : VacuumGradient),
      IsOpen U ∧ closure d.conductor5 ⊆ U ∧ EqOn f (d.eta t) U ∧
      VacuumEnergyExtension ⟨(closure d.conductor5)ᶜ,isClosed_closure.isOpen_compl⟩ f u J := by
  obtain ⟨f,U,ho,hs,he⟩ := vacuum_compact_datum (d.lifted_conductor_open_bounded geo).2 ((hc.eta_c2 t ht).1.of_le (by decide))
  obtain ⟨u,J,h⟩ := vacuum_energy_extension_exists ⟨(closure d.conductor5)ᶜ,isClosed_closure.isOpen_compl⟩ f
  exact ⟨f,U,u,J,ho,hs,he,h⟩

end Cowling
