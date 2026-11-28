module

public import Cowling.WeakRotationCovariance

@[expose] public section

/-! Invariance of the physical coefficients and uniqueness propagate initial axial
symmetry along the entire finite-energy trajectory. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

theorem rotation_cross3 (θ : ℝ) (v b : E 3) :
    cross3 (rotate θ v) (rotate θ b) = rotate θ (cross3 v b) := by
  ext i; fin_cases i <;> simp [rotate,cross3]
  · ring
  · ring
  · linear_combination (v 0*b 1-v 1*b 0)*(Real.sin_sq_add_cos_sq θ)

theorem velocity_rotates {G : Set (E 3)} {η₀ η₁ L : ℝ} {c : Coefficients}
    (hc : Admissible G c η₀ η₁ L) (θ : ℝ) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
      c.velocity r (rotate θ x) = rotate θ (c.velocity r x) ∧ c.eta (r,rotate θ x) = c.eta (r,x) := by
  filter_upwards [hc.1.2,hc.2.1.2,hc.2.2.1.2,hc.2.2.2.1.2] with r he ha hv hw
  filter_upwards [he θ,ha θ,hv θ,hw θ] with x h₁ h₂ h₃ h₄
  refine ⟨?_,h₁⟩
  ext i; fin_cases i <;> simp only [Coefficients.velocity,h₂,h₃,h₄] <;> simp [rotate] <;> ring

theorem conductorEmf_rotates {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L)
    {c : Coefficients} (hc : Admissible G c η₀ η₁ L) (θ : ℝ) (B J : ℝ → Field) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), conductorEmf G c (fieldRotation θ ∘ B) (fieldRotation θ ∘ J) r =
      fieldRotation θ (conductorEmf G c B J r) := by
  filter_upwards [conductorEmf_ae geo hη hL hc (fieldRotation θ ∘ B) (fieldRotation θ ∘ J),
    conductorEmf_ae geo hη hL hc B J,velocity_rotates hc θ] with r hrot hE hv
  apply Lp.ext
  filter_upwards [hrot,(axialRotation_preserves_volume θ).quasiMeasurePreserving.ae hE,fieldRotation_ae θ (conductorEmf G c B J r),
    fieldRotation_ae θ (B r),fieldRotation_ae θ (J r),(ae_restrict_iff' geo.isOpen.measurableSet).mp hv] with x hx h₁ h₂ hb hj hvel
  rw [hx,h₂,h₁]; by_cases hxG : x ∈ G
  · obtain ⟨hr,hε⟩ := hvel hxG
    simp only [conductorEmfFun,indicator_of_mem hxG,indicator_of_mem ((geo.rotational θ x).mpr hxG),comp_apply,hb,hj,hr,hε]
    change _ = rotationMap (-θ) (cross3 (rotate θ (c.velocity r x)) (B r (rotate θ x)) - _ • J r (rotate θ x))
    rw [map_sub,map_smul]
    change _ = rotate (-θ) (cross3 (rotate θ (c.velocity r x)) (B r (rotate θ x))) - _
    rw [←rotation_cross3,rotate_inverse]; rfl
  · have hz := mt (geo.rotational θ x).mp hxG
    simp only [conductorEmfFun,indicator_of_notMem hxG,indicator_of_notMem hz]
    exact (rotationMap (-θ)).map_zero.symm

theorem solution_rotated {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L)
    {c : Coefficients} (hc : Admissible G c η₀ η₁ L) {B J : ℝ → Field} (sol : Solution G c B J) (θ : ℝ) :
    Solution G c (fieldRotation θ ∘ B) (fieldRotation θ ∘ J) := by
  refine ⟨(fieldRotation θ).continuous.comp_continuousOn sol.continuous,?_,sol.graph.mono (fun _ hg => rotation_curlGraph geo hg θ),?_⟩
  · intro T hT
    have hj := sol.currentL2 T hT
    exact ((hj.norm.const_mul ‖fieldRotation θ‖).mono' ((fieldRotation θ).continuous.comp_aestronglyMeasurable hj.aestronglyMeasurable)
      (ae_of_all _ (fun r => (fieldRotation θ).le_opNorm (J r))))
  · intro f k hg s t hs hst
    have h := sol.faraday _ _ (rotation_curlGraph geo hg (-θ)) s t hs hst
    have hx : emfPair G c (fieldRotation θ ∘ B) (fieldRotation θ ∘ J) k =ᵐ[volume.restrict (Ici (0:ℝ))] emfPair G c B J (fieldRotation (-θ) k) := by
      filter_upwards [conductorEmf_rotates geo hη hL hc θ B J,conductorEmf_pair geo hη hL hc (fieldRotation θ ∘ B) (fieldRotation θ ∘ J),
        conductorEmf_pair geo hη hL hc B J] with r hr h₁ h₂
      rw [←h₁,←h₂,hr]
      calc
        _ = inner ℝ (fieldRotation θ (conductorEmf G c B J r)) k := real_inner_comm _ _
        _ = inner ℝ (conductorEmf G c B J r) (fieldRotation (-θ) k) := fieldRotation_inner ..
        _ = _ := real_inner_comm _ _
    have hr : Ioc s t ⊆ Ici 0 := fun _ h => hs.trans h.1.le
    have hI := ae_mono (Measure.restrict_mono hr (le_refl volume)) hx
    refine ⟨h.1.congr (Filter.EventuallyEq.symm hI),?_⟩
    simp only [comp_apply,fieldRotation_inner,integral_congr_ae hI,h.2]

theorem fieldRotation_fixed_iff (θ : ℝ) (b : Field) :
    fieldRotation θ b = b ↔ ∀ᵐ x ∂volume, b (rotate θ x) = rotate θ (b x) := by
  constructor
  · intro h
    have hx := fieldRotation_ae θ b; rw [h] at hx
    filter_upwards [hx] with x hb
    have h' := congrArg (rotate θ) hb
    simpa only [show ∀ y, rotate θ (rotate (-θ) y) = y from fun y => by simpa using rotate_inverse (-θ) y] using h'.symm
  · intro h; apply Lp.ext
    filter_upwards [h,fieldRotation_ae θ b] with x hx hr
    rw [hr,hx,rotate_inverse]

/-- Every finite-energy solution with axisymmetric initial magnetic field is
axisymmetric at every nonnegative time. The exceptional spatial set may depend on the rotation. -/
theorem solution_preserves_initial_symmetry {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ}
    (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (h₀ : Axisymmetric (B 0)) {t : ℝ} (ht : 0 ≤ t) : Axisymmetric (B t) := by
  intro θ
  have hinit := (fieldRotation_fixed_iff θ (B 0)).mpr (h₀ θ)
  have h := (solution_unique geo hη hη₁ hL hc (solution_rotated geo hη hL hc sol θ) sol hinit).1 ht
  exact (fieldRotation_fixed_iff θ (B t)).mp h

end Cowling.Weak
