module

public import Cowling.WeakComponentDamping
public import Cowling.WeakInitialWindow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Two scalar observations suffice for exponential decay of the original
magnetic field. The estimates can begin anywhere in the first unit interval.
Every constant in the conclusion is uniform in the fields, starting time and
choice of positive weight. -/
theorem weak_decay_of_scalar_observations {G : Set (E 3)} (geo : Geometry G) {a M L D δ : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ s ∈ Icc (0:ℝ) 1,
      ∀ W : ToroidalTestWeight G, (∀ᵐ x ∂angularMeasure, 1 ≤ W.value x) →
      (∀ T ≥ s, ∀ᵐ r ∂volume.restrict (Icc s T), ∃ u : poloidalEnergySpace,
        cylindricalCurl u = meridionalProjection (B r) ∧
        ‖poloidalRestriction geo u.val‖^2+(∫ x, W.value x*|physicalCirculation (B r) x| ∂angularMeasure)^2
          ≤ D*‖B 0‖^2*Real.exp (-δ*(r-s))) →
      ∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨C,hC,hdamp⟩ := solution_component_damping geo ha hM hL
  obtain ⟨Q,_,hQ,_,hlocal⟩ := solution_initial_window geo ha hM hL
  let σ := min (1/4) δ
  let w := 1+4*C
  let A := 2*C*D
  let Z := w*Real.exp (2*Q)+4*(w*A+A)
  have hσ : 0 < σ := lt_min (by norm_num) hδ
  have hsδ : σ ≤ δ := min_le_right ..
  have hs₄ : σ ≤ 1/4 := min_le_left ..
  have hw₁ : 1 ≤ w := by dsimp [w]; linarith
  have hw₀ := zero_lt_one.trans_le hw₁
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hv : 0 ≤ w*A+A := by positivity
  have hZ : w*Real.exp (2*Q) ≤ Z := by dsimp [Z]; linarith only [hv]
  have hZ₀ : 0 < Z := (mul_pos hw₀ (Real.exp_pos _)).trans_le hZ
  have hbudget : w*A+A ≤ (1/2-σ)*Z := by
    have hu : 4*(w*A+A) ≤ Z := by dsimp [Z]; linarith only [(mul_pos hw₀ (Real.exp_pos (2*Q))).le]
    nlinarith only [hu,mul_le_mul_of_nonneg_right hs₄ hZ₀.le]
  refine ⟨Z*Real.exp σ,σ,mul_pos hZ₀ (Real.exp_pos _),hσ,?_⟩
  intro c hc B J sol hsym s hs W hw hobs t ht
  let P := fun z => ‖meridionalProjection (B z)‖^2
  let T := fun z => ‖azimuthalProjection (B z)‖^2
  have hsplit z : P z+T z = ‖B z‖^2 := by linarith only [physical_component_energy_split (B z)]
  have hlocal' r (hr : r ∈ Icc (0:ℝ) 1) : ‖B r‖^2 ≤ Real.exp (2*Q)*‖B 0‖^2 :=
    ((hlocal hc sol).1 r hr.1).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hr.2)) (sq_nonneg _))
  have hshift {z : ℝ} (hz : z ≤ 1) :
      Real.exp (-σ*(t-z)) ≤ Real.exp σ*Real.exp (-σ*t) := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_of_le_one_right hσ.le hz]
  rcases le_total t s with hts|hst
  · have h := hlocal' t ⟨ht,hts.trans hs.2⟩
    have he := hshift (z := t) (hts.trans hs.2)
    simp only [sub_self,mul_zero,Real.exp_zero] at he
    have hz : Real.exp (2*Q) ≤ Z := ((by simpa using mul_le_mul_of_nonneg_right hw₁ (Real.exp_pos (2*Q)).le) : _ ≤ w*Real.exp (2*Q)).trans hZ
    nlinarith only [h,mul_le_mul_of_nonneg_right hz (sq_nonneg ‖B 0‖),
      mul_le_mul_of_nonneg_right he (mul_nonneg hZ₀.le (sq_nonneg ‖B 0‖))]
  · let p := fun z => ‖meridionalProjection (B z)‖^2/2
    let b := fun z => ‖azimuthalProjection (B z)‖^2/2
    have hP : P = fun z => 2*p z := by funext z; dsimp [p,P]; ring
    have hT : T = fun z => 2*b z := by funext z; dsimp [b,T]; ring
    have hsub : uIcc s t ⊆ uIcc 0 t := by rw [uIcc_of_le hst,uIcc_of_le ht]; exact Icc_subset_Icc_left hs.1
    obtain ⟨⟨hap,_⟩,⟨hab,_⟩⟩ := solution_component_energy_derivatives geo ha hM hL hc sol hsym ht
    have hacP : AbsolutelyContinuousOnInterval P s t := hP ▸ (hap.mono hsub).const_mul 2
    have hacT : AbsolutelyContinuousOnInterval T s t := hT ▸ (hab.mono hsub).const_mul 2
    have hμ := Measure.restrict_mono (Icc_subset_Icc_left (b := t) hs.1) (le_refl volume)
    have hboth : ∀ᵐ r ∂volume.restrict (Icc s t),
        deriv P r+P r ≤ A*‖B 0‖^2*Real.exp (-δ*(r-s)) ∧
        deriv T r+T r ≤ A*‖B 0‖^2*Real.exp (-δ*(r-s))+2*C*P r := by
      filter_upwards [ae_mono hμ (hdamp hc sol hsym t ht),hobs t hst] with r h₁ h₂
      obtain ⟨u,hu,hscalar⟩ := h₂
      have hm := h₁.1 u hu
      have ht' := h₁.2 W hw
      have hdp : deriv P r+P r = 2*(deriv p r+p r) := by rw [hP,deriv_const_mul_field]; ring
      have hdt : deriv T r+T r = 2*(deriv b r+b r) := by rw [hT,deriv_const_mul_field]; ring
      rw [hdp,hdt]
      change deriv p r+p r ≤ _ at hm
      change deriv b r+b r ≤ C*(P r+_) at ht'
      dsimp [A]
      let N := ∫ x, W.value x*|physicalCirculation (B r) x| ∂angularMeasure
      change _+N^2 ≤ _ at hscalar; change _ ≤ C*(P r+N^2) at ht'
      constructor <;> nlinarith only [hm,ht',mul_le_mul_of_nonneg_left hscalar hC,
        mul_nonneg hC (sq_nonneg N),mul_nonneg hC (sq_nonneg ‖poloidalRestriction geo u.val‖)]
    have hstart : w*P s+T s ≤ Z*‖B 0‖^2 := by
      have ht₀ : 0 ≤ T s := sq_nonneg _
      have h := mul_le_mul_of_nonneg_left (hlocal' s hs) hw₀.le
      rw [←hsplit] at h
      nlinarith only [h,mul_le_mul_of_nonneg_right hw₁ ht₀,mul_le_mul_of_nonneg_right hZ (sq_nonneg ‖B 0‖)]
    have he := energy_from_component_inequalities (B := B) (P := P) (T := T) (Aₚ := A) (Aₐ := A)
      (c := 2*C) hst hw₁ (by dsimp [w]; linarith) hsδ hv hbudget hacP hacT
      (fun z _ => ⟨sq_nonneg _,sq_nonneg _⟩) hstart (hsplit t).symm
      (hboth.mono (fun _ h => h.1)) (hboth.mono (fun _ h => h.2))
    nlinarith only [he,mul_le_mul_of_nonneg_right (hshift hs.2) (mul_nonneg hZ₀.le (sq_nonneg ‖B 0‖))]

end Cowling.Weak
