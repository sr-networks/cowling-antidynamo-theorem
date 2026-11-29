module

public import Cowling.ClassicalCavityPoincare
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- Planar test functions are smooth on the whole meridional plane. Their
traces on a cavity wall are unrestricted. -/
abbrev CavityProbe := TestFunction (⊤ : TopologicalSpace.Opens (E 2)) ℝ ⊤

/-- A bounded linear functional of a family of test vectors is represented
by a vector in the Hilbert space, even if the family is not dense. -/
theorem cavity_hilbert_representation {P H : Type*} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : P →ₗ[ℝ] H) (F : P →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ p, |F p| ≤ K*‖T p‖) :
    ∃ v : H, ‖v‖ ≤ K ∧ ∀ p, inner ℝ v (T p) = F p := by
  have hker : LinearMap.ker T ≤ LinearMap.ker F := by
    intro p hp
    have h := hb p
    rw [LinearMap.mem_ker.mp hp,norm_zero,mul_zero,abs_nonpos_iff] at h
    exact h
  let S := T.range
  let L : S →ₗ[ℝ] ℝ := ((LinearMap.ker T).liftQ F hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hL (p : P) : L (T.rangeRestrict p) = F p := by
    have e : T.quotKerEquivRange (Submodule.Quotient.mk p) = T.rangeRestrict p := Subtype.ext rfl
    rw [←e]
    simp [L]
  have hnorm (u : S) : ‖L u‖ ≤ K*‖u‖ := by
    obtain ⟨p,hp⟩ := u.2
    have he : T.rangeRestrict p = u := Subtype.ext hp
    rw [←he,hL]
    exact hb p
  let L' := L.mkContinuous K hnorm
  obtain ⟨A,hA,hAn⟩ := exists_extension_norm_eq S L'
  let v := (InnerProductSpace.toDual ℝ H).symm A
  have hn : ‖v‖ = ‖A‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map _
  refine ⟨v,hn.le.trans (hAn.le.trans (L'.opNorm_le_bound hK hnorm)),?_⟩
  intro p
  exact InnerProductSpace.toDual_symm_apply.trans ((hA (T.rangeRestrict p)).trans (hL p))

theorem cavity_gradient_memLp {D : Set (E 2)} (hD : MeasurableSet D) (hbd : Bornology.IsBounded D)
    (φ : CavityProbe) : MemLp (gradient φ) 2 (volume.restrict D) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hbd.measure_lt_top⟩
  have hc := cartesian_gradient_continuous (φ.contDiff.of_le (m := 1) (by simp))
  obtain ⟨K,h⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable K (ae_restrict_of_forall_mem hD (fun x hx => h x (subset_closure hx)))

def cavityGradientMap {D : Set (E 2)} (hD : MeasurableSet D) (hbd : Bornology.IsBounded D) :
    CavityProbe →ₗ[ℝ] Lp (E 2) 2 (volume.restrict D) where
  toFun φ := (cavity_gradient_memLp hD hbd φ).toLp (gradient φ)
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(cavity_gradient_memLp hD hbd (φ+ψ)).coeFn_toLp,(cavity_gradient_memLp hD hbd φ).coeFn_toLp,
      (cavity_gradient_memLp hD hbd ψ).coeFn_toLp,Lp.coeFn_add ((cavity_gradient_memLp hD hbd φ).toLp _) ((cavity_gradient_memLp hD hbd ψ).toLp _)]
      with x ha hb hc hd
    rw [ha,hd,Pi.add_apply,hb,hc]
    ext i
    change fderiv ℝ (fun y => φ y+ψ y) x _ = (fderiv ℝ (φ : E 2 → ℝ) x _)+(fderiv ℝ (ψ : E 2 → ℝ) x _)
    rw [fderiv_fun_add (φ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x)]
    rfl
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(cavity_gradient_memLp hD hbd (c • φ)).coeFn_toLp,(cavity_gradient_memLp hD hbd φ).coeFn_toLp,
      Lp.coeFn_smul c ((cavity_gradient_memLp hD hbd φ).toLp _)] with x ha hb hc
    change _ = (c • (cavity_gradient_memLp hD hbd φ).toLp _) x
    rw [ha,hc,Pi.smul_apply,hb]
    ext i
    change fderiv ℝ (fun y => c*φ y) x _ = c*fderiv ℝ (φ : E 2 → ℝ) x _
    simp only [fderiv_fun_mul (differentiableAt_const _) (φ.contDiff.differentiable (by simp) x),
      fderiv_const_apply,smul_zero,add_zero,smul_apply,smul_eq_mul]

theorem cavity_gradient_mass_L2 {D : Set (E 2)} (hD : MeasurableSet D) (hbd : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : CavityProbe, cavityGradientMass D φ ≤ C*‖cavityGradientMap hD hbd φ‖ := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hbd.measure_lt_top⟩
  have ho : MemLp (fun _ : E 2 => (1 : ℝ)) 2 μ := memLp_const _
  let one := ho.toLp _
  refine ⟨‖one‖,norm_nonneg _,?_⟩
  intro φ
  have hg := cavity_gradient_memLp hD hbd φ
  let q := hg.norm.toLp _
  have hn : ‖q‖ = ‖cavityGradientMap hD hbd φ‖ := by
    change ‖hg.norm.toLp _‖ = ‖hg.toLp _‖
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ hg.aestronglyMeasurable]
  have hi : inner ℝ one q = cavityGradientMass D φ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ho.coeFn_toLp,hg.norm.coeFn_toLp] with p h₁ h₂
    change one p = 1 at h₁
    change q p = ‖gradient φ p‖ at h₂
    rw [h₁,h₂,Real.inner_apply,one_mul]
  rw [←hi,←hn]
  exact real_inner_le_norm ..

theorem cavity_source_integrable {D : Set (E 2)} (hD : MeasurableSet D) (hbd : Bornology.IsBounded D)
    {f : E 2 → ℝ} (hf : IntegrableOn f D) {φ : E 2 → ℝ} (hc : Continuous φ) :
    IntegrableOn (fun x => f x*φ x) D := by
  obtain ⟨K,h⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact hf.mul_bdd hc.aestronglyMeasurable (ae_restrict_of_forall_mem hD (fun x hx => h x (subset_closure hx)))

def cavitySourceMap {D : Set (E 2)} (hD : MeasurableSet D) (hbd : Bornology.IsBounded D)
    {f : E 2 → ℝ} (hf : IntegrableOn f D) : CavityProbe →ₗ[ℝ] ℝ where
  toFun φ := ∫ x in D, f x*φ x
  map_add' φ ψ := by
    change (∫ x in D, f x*(φ x+ψ x)) = _
    simp only [mul_add]
    exact integral_add (cavity_source_integrable hD hbd hf φ.continuous) (cavity_source_integrable hD hbd hf ψ.continuous)
  map_smul' c φ := by
    change (∫ x in D, f x*(c*φ x)) = c*∫ x in D, f x*φ x
    simp_rw [mul_left_comm (f _) c,integral_const_mul]

/-- Every bounded zero-mean source on a bounded connected smooth cavity has
a square-integrable vector correction. Testing the identity against whole-plane
probes, including probes nonzero on the wall, imposes the zero normal flux.
The norm bound depends only on the cavity and the source bound. -/
theorem smooth_cavity_divergence_correction {D : Set (E 2)} (ho : IsOpen D) (hbd : Bornology.IsBounded D)
    (hc : IsConnected D) (hw : Weak.SmoothBoundary D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E 2 → ℝ) (M : ℝ), 0 ≤ M → IntegrableOn f D →
      (∀ᵐ x ∂volume.restrict D, |f x| ≤ M) → (∫ x in D, f x) = 0 →
      ∃ V : Lp (E 2) 2 (volume.restrict D), ‖V‖ ≤ C*M ∧ ∀ φ : CavityProbe,
        (∫ x in D, inner ℝ (V x) (gradient φ x)) = ∫ x in D, f x*φ x := by
  obtain ⟨a,ha⟩ := hc.nonempty
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp ho a ha
  let B := ball a r
  obtain ⟨K,hK,hp⟩ := smooth_cavity_poincare ho hbd hc hw hr hB
  obtain ⟨L,hL,hm⟩ := cavity_gradient_mass_L2 ho.measurableSet hbd
  let T := cavityGradientMap ho.measurableSet hbd
  refine ⟨K*L,mul_nonneg hK hL,?_⟩
  intro f M hM hf hb hz
  let F := cavitySourceMap ho.measurableSet hbd hf
  have bound (φ : CavityProbe) : |F φ| ≤ (K*L*M)*‖T φ‖ := by
    let c := cavityMean B φ
    have he : F φ = ∫ x in D, f x*(φ x-c) := by
      change (∫ x in D, f x*φ x) = _
      simp only [mul_sub]
      rw [integral_sub (cavity_source_integrable ho.measurableSet hbd hf φ.continuous) (hf.mul_const c),integral_mul_const,hz,zero_mul,sub_zero]
    have hosc : |F φ| ≤ M*cavityOsc D φ c := by
      rw [he]
      apply abs_integral_le_integral_abs.trans
      change _ ≤ M*∫ x in D, |φ x-c|
      rw [←integral_const_mul]
      apply integral_mono_ae (cavity_source_integrable ho.measurableSet hbd hf (φ.continuous.sub continuous_const)).abs
        (cavity_continuous_integrable hbd ((φ.continuous.sub continuous_const).abs.const_mul M))
      filter_upwards [hb] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    calc
      _ ≤ _ := hosc
      _ ≤ M*(K*cavityGradientMass D φ) := mul_le_mul_of_nonneg_left (hp φ (φ.contDiff.of_le (by simp))) hM
      _ ≤ M*(K*(L*‖T φ‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm φ) hK) hM
      _ = _ := by ring
  obtain ⟨V,hV,h⟩ := cavity_hilbert_representation T F (by positivity) bound
  refine ⟨V,hV,?_⟩
  intro φ
  calc
    _ = inner ℝ V (T φ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(cavity_gradient_memLp ho.measurableSet hbd φ).coeFn_toLp] with x hx
      change T φ x = gradient φ x at hx
      rw [hx]
    _ = _ := h φ

end Cowling
