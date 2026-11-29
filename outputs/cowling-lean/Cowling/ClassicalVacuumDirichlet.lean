module

public import Cowling.ClassicalVacuumEnergySpace
public import Cowling.ClassicalTransmission

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- A finite-energy harmonic extension is a limit of perturbations of a lift
by tests supported in the open vacuum. Its gradient pairs to zero against
every vacuum variation, which is the weak Laplace equation. -/
structure VacuumEnergyExtension (D : TopologicalSpace.Opens (E 5)) (f : VacuumEnergyTest ⊤)
    (u : VacuumPotential) (J : VacuumGradient) : Prop where
  approximation : ∃ φ : ℕ → VacuumEnergyTest D,
    Tendsto (fun k => vacuumTestValue (φ k)) atTop (𝓝 (vacuumTestValue f-u)) ∧
    Tendsto (fun k => vacuumTestGradient (φ k)) atTop (𝓝 (vacuumTestGradient f-J))
  harmonic : ∀ v : VacuumEnergyTest D, inner ℝ J (vacuumTestGradient v) = 0

/-- Orthogonal projection of the lifted gradient and the homogeneous Sobolev
inequality construct a finite-energy harmonic extension on any open vacuum,
including disconnected and unbounded vacuum regions. -/
theorem vacuum_energy_extension_exists (D : TopologicalSpace.Opens (E 5)) (f : VacuumEnergyTest ⊤) :
    ∃ u J, VacuumEnergyExtension D f u J := by
  let S := vacuumVariationSpace D
  let V := S.starProjection (vacuumTestGradient f)
  have hV : V ∈ S := (S.orthogonalProjectionOnto (vacuumTestGradient f)).property
  have hcl : V ∈ closure (Set.range (vacuumTestGradient (U := D))) := hV
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose φ hφ using hv
  have hseq : Tendsto (fun k => vacuumTestGradient (φ k)) atTop (𝓝 V) := hlim.congr (fun k => (hφ k).symm)
  obtain ⟨P,hP⟩ := vacuum_potential_recovery_exists D
  refine ⟨vacuumTestValue f-P V,vacuumTestGradient f-V,⟨φ,?_,?_⟩,?_⟩
  · rw [sub_sub_cancel]
    simpa only [Function.comp_def,hP] using (P.continuous.tendsto V).comp hseq
  · rwa [sub_sub_cancel]
  · exact fun v => S.starProjection_inner_eq_zero _ _ (vacuum_test_gradient_mem_variations v)

/-- The gradient correction has zero trace in the energy closure, and the
harmonic gradient is orthogonal to that entire closed space. -/
theorem VacuumEnergyExtension.variations {D f u J} (h : VacuumEnergyExtension D f u J) :
    vacuumTestGradient f-J ∈ vacuumVariationSpace D ∧
    ∀ v ∈ vacuumVariationSpace D, inner ℝ J v = 0 := by
  obtain ⟨φ,_,hg⟩ := h.approximation
  refine ⟨mem_closure_of_tendsto hg (Eventually.of_forall (fun k => Set.mem_range_self (φ k))),?_⟩
  have hclosed : IsClosed {v : VacuumGradient | inner ℝ J v = 0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (by rintro _ ⟨v,rfl⟩; exact h.harmonic v) hclosed

/-- Both the scalar potential and the gradient are unique in the finite-energy
Dirichlet class. -/
theorem VacuumEnergyExtension.unique {D f u J v K} (h : VacuumEnergyExtension D f u J)
    (k : VacuumEnergyExtension D f v K) : u = v ∧ J = K := by
  have hm : J-K ∈ vacuumVariationSpace D := by
    convert (vacuumVariationSpace D).sub_mem k.variations.1 h.variations.1 using 1
    abel
  have hz : inner ℝ (J-K) (J-K) = 0 := by rw [inner_sub_left,h.variations.2 _ hm,k.variations.2 _ hm,sub_self]
  have he := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  obtain rfl := he
  obtain ⟨P,hP⟩ := vacuum_potential_recovery_exists D
  have recover {w} (hw : VacuumEnergyExtension D f w J) : P (vacuumTestGradient f-J) = vacuumTestValue f-w := by
    obtain ⟨φ,hu,hJ⟩ := hw.approximation
    exact tendsto_nhds_unique (((P.continuous.tendsto _).comp hJ).congr (fun n => hP (φ n))) hu
  exact ⟨sub_right_injective ((recover h).symm.trans (recover k)),rfl⟩

/-- Taking limits in the zero-trace approximations identifies both the
potential and its gradient almost everywhere with the original lift outside
the open vacuum. -/
theorem VacuumEnergyExtension.matches_lift {D f u J} (h : VacuumEnergyExtension D f u J) :
    u =ᵐ[volume.restrict (D : Set (E 5))ᶜ] (f : E 5 → ℝ) ∧
    J =ᵐ[volume.restrict (D : Set (E 5))ᶜ] gradient f := by
  obtain ⟨φ,hφ,hg⟩ := h.approximation
  let W := (D : Set (E 5))ᶜ
  have hW : MeasurableSet W := D.isOpen.measurableSet.compl
  have zeros {F : Type} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
      {v : ℕ → Lp F p (volume : Measure (E 5))} {b : Lp F p (volume : Measure (E 5))}
      (ht : Tendsto v atTop (𝓝 b)) (he : ∀ k, (v k : E 5 → F) =ᵐ[volume.restrict W] 0) :
      (b : E 5 → F) =ᵐ[volume.restrict W] 0 := by
    obtain ⟨a,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    filter_upwards [ae_restrict_of_ae (s := W) ha,ae_all_iff.mpr (fun k : ℕ => he (a k))] with x hx hz
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr (fun k => (hz k).symm))
  have h0 := zeros (F := ℝ) (v := fun k => vacuumTestValue (φ k)) hφ (fun k => by
    filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae (s := W) (vacuum_test_value_ae (φ k))] with x hx he
    exact he.trans ((φ k).zero_on_compl hx))
  have h1 := zeros (F := E 5) (v := fun k => vacuumTestGradient (φ k)) hg (fun k => by
    filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae (s := W) (vacuum_test_gradient_ae (φ k))] with x hx he
    rw [he]
    have hout : x ∉ tsupport (φ k : E 5 → ℝ) := fun hmem => hx ((φ k).tsupport_subset hmem)
    apply (InnerProductSpace.toDual ℝ (E 5)).injective
    rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ hout]
    exact (map_zero _).symm)
  constructor
  · filter_upwards [h0,ae_restrict_of_ae (s := W) (Lp.coeFn_sub (vacuumTestValue f) u),
      ae_restrict_of_ae (s := W) (vacuum_test_value_ae f)] with x hz he hf
    exact (sub_eq_zero.mp (he.symm.trans hz)).symm.trans hf
  · filter_upwards [h1,ae_restrict_of_ae (s := W) (Lp.coeFn_sub (vacuumTestGradient f) J),
      ae_restrict_of_ae (s := W) (vacuum_test_gradient_ae f)] with x hz he hf
    exact (sub_eq_zero.mp (he.symm.trans hz)).symm.trans hf

/-- Integration against a compactly supported test after a fixed linear
functional is continuous in the whole-space power norm. -/
theorem vacuum_test_pair_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (A : F →L[ℝ] ℝ) {ψ : E 5 → ℝ}
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Continuous (fun u : Lp F p (volume : Measure (E 5)) => ∫ x, A (u x)*ψ x) := by
  let q : ℝ≥0∞ := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  have : Fact (1 ≤ q) := by simp [fact_iff,q]
  let B := (ContinuousLinearMap.mul ℝ ℝ).comp A
  have hm := hc.memLp_of_hasCompactSupport hk (μ := volume) (p := q)
  let L := (B.lpPairing volume p q).flip (hm.toLp _)
  have he (u : Lp F p (volume : Measure (E 5))) : L u = ∫ x, A (u x)*ψ x := by
    change B.lpPairing volume p q u (hm.toLp _) = _
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]; rfl
  exact L.continuous.congr he

/-- The vector field supplied by the variational construction is the
distributional gradient of the scalar potential on the entire space. -/
theorem VacuumEnergyExtension.weak_gradient {D f u J} (h : VacuumEnergyExtension D f u J)
    (p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤) (i : Fin 5) :
    (∫ x, u x*spatialPartial i p x) = -(∫ x, J x i*p x) := by
  let dψ : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤ := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) p
  have hdψ : (dψ : E 5 → ℝ) = spatialPartial i p := by
    funext x
    change ((TestFunction.fderivCLM ℝ ⊤ ⊤ p) x) (EuclideanSpace.single i 1) = _
    simp [TestFunction.fderivCLM_apply,spatialPartial]
  have hc₁ : Continuous (fun w : VacuumPotential => ∫ x, w x*spatialPartial i p x) := by
    rw [←hdψ]
    exact vacuum_test_pair_continuous (.id ℝ ℝ) dψ.continuous dψ.hasCompactSupport
  have hc₂ : Continuous (fun K : VacuumGradient => -(∫ x, K x i*p x)) :=
    (vacuum_test_pair_continuous (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ) p.continuous p.hasCompactSupport).neg
  obtain ⟨φ,hφ,hg⟩ := h.approximation
  have he (k : ℕ) : (∫ x, (vacuumTestValue f-vacuumTestValue (φ k)) x*spatialPartial i p x) =
      -(∫ x, (vacuumTestGradient f-vacuumTestGradient (φ k)) x i*p x) := by
    let F := (f : E 5 → ℝ)-(φ k : E 5 → ℝ)
    have hF : ContDiff ℝ 1 F := f.contDiff.sub (φ k).contDiff
    calc _ = ∫ x, F x*spatialPartial i p x := by
           apply integral_congr_ae
           filter_upwards [Lp.coeFn_sub (vacuumTestValue f) (vacuumTestValue (φ k)),vacuum_test_value_ae f,vacuum_test_value_ae (φ k)] with x hs hf hk
           rw [hs,Pi.sub_apply,hf,hk]
           rfl
         _ = -(∫ x, spatialPartial i F x*p x) := (locally_lipschitz_partial_pair hF.locallyLipschitz i p).2
         _ = _ := by
           congr 1
           apply integral_congr_ae
           filter_upwards [Lp.coeFn_sub (vacuumTestGradient f) (vacuumTestGradient (φ k)),vacuum_test_gradient_ae f,vacuum_test_gradient_ae (φ k)] with x hs hf hk
           rw [hs,Pi.sub_apply,hf,hk]
           unfold spatialPartial F
           rw [fderiv_sub (f.contDiff.differentiable (by simp) x) ((φ k).contDiff.differentiable (by simp) x)]
           rfl
  have h₁ : Tendsto (fun k => vacuumTestValue f-vacuumTestValue (φ k)) atTop (𝓝 u) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := vacuumTestValue f)).sub hφ
  have h₂ : Tendsto (fun k => vacuumTestGradient f-vacuumTestGradient (φ k)) atTop (𝓝 J) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := vacuumTestGradient f)).sub hg
  exact tendsto_nhds_unique (((hc₁.tendsto u).comp h₁).congr he) ((hc₂.tendsto J).comp h₂)

/-- A compact test multiplied by a fixed component of a power-integrable
field is integrable in the entire five-dimensional space. -/
theorem vacuum_test_pair_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (u : Lp F p (volume : Measure (E 5))) (A : F →L[ℝ] ℝ)
    {ψ : E 5 → ℝ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Integrable (fun x => A (u x)*ψ x) volume := by
  let q : ℝ≥0∞ := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  exact memLp_one_iff_integrable.mp (((ContinuousLinearMap.mul ℝ ℝ).comp A).memLp_of_bilin 1
    (Lp.memLp u) (hc.memLp_of_hasCompactSupport hk (p := q)))

/-- The Laplacian of the constructed scalar potential is zero in distributions
throughout the open vacuum, including unbounded and enclosed components. -/
theorem VacuumEnergyExtension.distributional_laplacian {D f u J} (h : VacuumEnergyExtension D f u J)
    (φ : TestFunction D ℝ ⊤) : (∫ x, u x*laplacian φ x) = 0 := by
  let T := TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤
  let p : T := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
  let P (i : Fin 5) (v : T) : T := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) v
  have hP (i : Fin 5) (v : T) : (P i v : E 5 → ℝ) = spatialPartial i v := by
    funext x
    change ((TestFunction.fderivCLM ℝ ⊤ ⊤ v) x) (EuclideanSpace.single i 1) = _
    simp [TestFunction.fderivCLM_apply,spatialPartial]
  let w : VacuumEnergyTest D := ⟨φ,φ.contDiff.of_le (by simp),φ.hasCompactSupport,φ.tsupport_subset⟩
  have h₁ (i : Fin 5) : Integrable (fun x => u x*spatialPartial i (spatialPartial i p) x) volume := by
    simpa only [hP,ContinuousLinearMap.id_apply] using vacuum_test_pair_integrable u (.id ℝ ℝ) (P i (P i p)).continuous (P i (P i p)).hasCompactSupport
  have h₂ (i : Fin 5) : Integrable (fun x => J x i*spatialPartial i p x) volume := by
    have hp (v : E 5) : (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ) v = v i := rfl
    simpa only [hP,hp] using vacuum_test_pair_integrable J (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ) (P i p).continuous (P i p).hasCompactSupport
  have he (i : Fin 5) := h.weak_gradient (P i p) i
  simp only [hP] at he
  have hh : (∫ x, ∑ i : Fin 5, J x i*spatialPartial i p x) = inner ℝ J (vacuumTestGradient w) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [vacuum_test_gradient_ae w] with x hx
    rw [hx]
    simp [PiLp.inner_apply,gradient,mul_comm,p,w]
    rfl
  change (∫ x, u x*laplacian p x) = 0
  simp only [laplacian,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h₁ i)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib,←integral_finsetSum _ (fun i _ => h₂ i),hh,h.harmonic,neg_zero]

end Cowling
