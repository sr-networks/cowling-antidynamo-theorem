module

public import Cowling.WeakUnsignedCirculation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Control of the unsigned toroidal circulation alone closes the total-energy
estimate for the complete coefficient class. A positive mass decay rate gives a
positive energy decay rate. A uniform mass bound gives a uniform energy bound. -/
theorem weak_energy_of_unsigned_circulation {G : Set (E 3)} (geo : Geometry G) {a M L D δ : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    ∃ K σ : ℝ, 0 < K ∧ 0 ≤ σ ∧ (0 < δ → 0 < σ) ∧
      ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J → Axisymmetric (B 0) →
      (∀ᵐ r ∂volume.restrict (Ici (1:ℝ)), (unsignedCirculation (B r))^2 ≤ D*‖B 0‖^2*Real.exp (-δ*(r-1))) →
      ∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨P,β,hP,hβ,hmer⟩ := weak_meridional_energy_decay_general geo ha hM hL
  obtain ⟨C,hC,hdamp⟩ := solution_component_damping geo ha hM hL
  obtain ⟨Q,_,hQ,_,hlocal⟩ := solution_initial_window geo ha hM hL
  let σ := min (1/2) (min β δ)
  let A := C*(P+D)
  let U := Real.exp (2*Q)+2*A
  have hσ : 0 ≤ σ := le_min (by norm_num) (le_min hβ.le hδ)
  have hσ₁ : σ ≤ 1/2 := min_le_left ..
  have hσβ : σ ≤ β := (min_le_right ..).trans (min_le_left ..)
  have hσδ : σ ≤ δ := (min_le_right ..).trans (min_le_right ..)
  have hA : 0 ≤ A := mul_nonneg hC (add_nonneg hP.le hD)
  have hU₀ : Real.exp (2*Q) ≤ U := by dsimp [U]; linarith
  have hU := (Real.exp_pos _).trans_le hU₀
  have hbudget : A ≤ (1-σ)*U := by
    have hhalf : A ≤ (1/2)*U := by dsimp [U]; linarith only [(Real.exp_pos (2*Q)).le]
    exact hhalf.trans (mul_le_mul_of_nonneg_right (by linarith only [hσ₁]) hU.le)
  let K := P+2*U*Real.exp σ
  have hk₁ : U*Real.exp σ ≤ K := by dsimp [K]; nlinarith only [hP.le,mul_nonneg hU.le (Real.exp_pos σ).le]
  refine ⟨K,σ,(mul_pos hU (Real.exp_pos _)).trans_le hk₁,hσ,fun h => lt_min (by norm_num) (lt_min hβ h),?_⟩
  intro c hc B J sol hsym hm t ht
  let b := fun r => ‖azimuthalProjection (B r)‖^2/2
  let e := ‖B 0‖^2
  have he : 0 ≤ e := sq_nonneg _
  have hsmall r (hr : r ∈ Icc (0:ℝ) 1) : ‖B r‖^2 ≤ U*e :=
    ((hlocal hc sol).1 _ hr.1).trans (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity : 0 ≤ 2*Q) hr.2)).trans hU₀) he)
  have hshift : Real.exp (-σ*(t-1)) = Real.exp σ*Real.exp (-σ*t) := by rw [←Real.exp_add]; congr 1; ring
  by_cases ht₁ : t ≤ 1
  · have hu := hsmall t ⟨ht,ht₁⟩
    have hgain : 1 ≤ Real.exp σ*Real.exp (-σ*t) := by rw [←hshift,Real.one_le_exp_iff]; nlinarith only [mul_nonneg hσ (sub_nonneg.mpr ht₁)]
    calc
      _ ≤ U*e := hu
      _ ≤ (U*e)*(Real.exp σ*Real.exp (-σ*t)) := le_mul_of_one_le_right (mul_nonneg hU.le he) hgain
      _ = (U*Real.exp σ)*Real.exp (-σ*t)*e := by ring
      _ ≤ K*Real.exp (-σ*t)*e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁ (Real.exp_pos _).le) he
  have h1t := le_of_not_ge ht₁
  have hp (r : ℝ) (hr : 1 ≤ r) : ‖meridionalProjection (B r)‖^2 ≤ P*e*Real.exp (-σ*(r-1)) := by
    have h := hmer hc sol hsym r (by linarith)
    have hx : Real.exp (-β*r) ≤ Real.exp (-σ*(r-1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hσβ (show 0 ≤ r by linarith),hσ]
    calc
      _ ≤ P*Real.exp (-β*r)*e := h
      _ = P*e*Real.exp (-β*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (mul_nonneg hP.le he)
  obtain ⟨_,hab⟩ := solution_component_energy_derivatives geo ha hM hL hc sol hsym ht
  have hb : AbsolutelyContinuousOnInterval b 1 t := hab.1.mono (by
    rw [uIcc_of_le ht,uIcc_of_le h1t]; exact Icc_subset_Icc_left zero_le_one)
  have hinit : b 1 ≤ U*e := by
    dsimp [b]
    linarith only [hsmall 1 ⟨zero_le_one,le_rfl⟩,physical_component_energy_split (B 1),sq_nonneg ‖meridionalProjection (B 1)‖,sq_nonneg ‖azimuthalProjection (B 1)‖]
  have hen : b t ≤ U*e*Real.exp (-σ*(t-1)) := by
    apply ac_forced_energy_bound (κ := 1) (r := σ) h1t hb (mul_nonneg hA he) le_rfl hinit
      ((mul_le_mul_of_nonneg_right hbudget he).trans_eq (mul_assoc ..))
    have hi := Measure.restrict_mono (Icc_subset_Icc_left (b := t) zero_le_one) (le_refl volume)
    have hmass := ae_mono (Measure.restrict_mono (show Icc (1:ℝ) t ⊆ Ici 1 from fun _ h => h.1) (le_refl volume)) hm
    filter_upwards [ae_mono hi (hdamp hc sol hsym t ht),hmass,ae_restrict_mem measurableSet_Icc] with r hr hm' hmem
    have hd := hr.2 (unitCirculationWeight G) (ae_of_all _ (fun _ => le_rfl))
    simp only [unitCirculationWeight,one_mul] at hd
    rw [one_mul]
    have hme : e*Real.exp (-δ*(r-1)) ≤ e*Real.exp (-σ*(r-1)) := by
      apply mul_le_mul_of_nonneg_left _ he
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hσδ (sub_nonneg.mpr hmem.1)]
    have hm'': (unsignedCirculation (B r))^2 ≤ D*e*Real.exp (-σ*(r-1)) := by
      apply hm'.trans; simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hme hD
    exact hd.trans ((mul_le_mul_of_nonneg_left (add_le_add (hp r hmem.1) hm'') hC).trans_eq (by dsimp [A]; ring))
  have hmt := hmer hc sol hsym t ht
  have hmt' : ‖meridionalProjection (B t)‖^2 ≤ P*Real.exp (-σ*t)*e := hmt.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hσβ ht])) hP.le) he)
  rw [hshift] at hen
  have hsum := physical_component_energy_split (B t)
  dsimp [b] at hen
  dsimp [K]
  linarith only [hsum,hmt',hen]

end Cowling.Weak
