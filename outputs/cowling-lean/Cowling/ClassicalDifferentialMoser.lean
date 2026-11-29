module

public import Cowling.ClassicalMoserNormGain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling
open Weak

/-- On a fixed smooth conductor the differential power estimate implies
every finite-exponent step of the Moser iteration. The test exponent, the
regularization of the input and the position of the slab do not enter the constant. -/
theorem moser_steps_of_differential_power {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (wall : SmoothBoundary G) {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (R : ℝ × E 5 → ℝ), (∀ q, 0 < R q) →
      (∀ q ∈ Icc (t-1) t ×ˢ closure G, ContDiffAt ℝ 1 R q) →
      (∀ p ≥ (2:ℝ), ∀ s ∈ Ioo (t-1) t,
        let E₀ (v : ℝ) := ∫ x in G, (R (v,x))^p
        let U (x : E 5) := (R (s,x))^(p/2)
        DifferentiableAt ℝ E₀ s ∧ deriv E₀ s+θ*(∫ x in G, ‖gradient U x‖^2) ≤ M*p^4*E₀ s) →
      MoserStepOn G t C R := by
  obtain ⟨K,hK,hs⟩ := conductor_parabolic_sobolev_slice ho hb wall
  let C := (1+K*(1+θ⁻¹))*(1+M)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t R hpos hR energy n
  let p := moserExponent n
  let r := moserRadius n
  let r' := moserRadius (n+1)
  let F (s : ℝ) := ∫ x in G, (R (s,x))^p
  let U (q : ℝ × E 5) := (R q)^(p/2)
  let J (s : ℝ) := ∫ x in G, ‖gradient (fun y => U (s,y)) x‖^2
  let H (s : ℝ) := ∫ x in G, (R (s,x))^(p*(7/5:ℝ))
  let S := Icc (t-1) t ×ˢ closure G
  have hp : 2 ≤ p := by
    have h := one_le_pow₀ (by norm_num : 1 ≤ (7/5:ℝ)) (n := n)
    dsimp only [p,moserExponent]; linarith
  have hp0 := moserExponent_pos n
  have h' : 0 ≤ r' := by dsimp only [r',moserRadius]; positivity
  have hrr : r' < r := sub_pos.mp (inv_pos.mp (by change 0 < (moserRadius n-moserRadius (n+1))⁻¹; rw [moserRadius_gap]; positivity))
  have hr : r ≤ 1 := by
    have h := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) (n := n)
    dsimp only [r,moserRadius]; rw [pow_succ]; linarith
  have hsub : Icc (t-r) t ⊆ Icc (t-1) t := Icc_subset_Icc (sub_le_sub_left hr t) le_rfl
  have openSub : Ioo (t-r) t ⊆ Ioo (t-1) t := Ioo_subset_Ioo (sub_le_sub_left hr t) le_rfl
  have rc : ContinuousOn R S := fun q hq => (hR q hq).continuousAt.continuousWithinAt
  have ui (q : ℝ × E 5) (hq : q ∈ S) : ContDiffAt ℝ 1 U q := (hR q hq).rpow_const_of_ne (hpos q).ne'
  have uc (q : ℝ × E 5) (hq : q ∈ S) : ContinuousAt (fun q : ℝ × E 5 => ‖gradient (fun y => U (q.1,y)) q.2‖^2) q :=
    (joint_spatial_gradient_continuousAt (ui _ hq)).norm.pow 2
  have Fc : ContinuousOn F (Icc (t-r) t) := (conductor_time_integral_continuous ho hb
    ((Real.continuous_rpow_const hp0.le).comp_continuousOn rc)).mono hsub
  have Hc : ContinuousOn H (Icc (t-r) t) := (conductor_time_integral_continuous ho hb
    ((Real.continuous_rpow_const (mul_nonneg hp0.le (by norm_num : 0 ≤ (7/5:ℝ)))).comp_continuousOn rc)).mono hsub
  have Jc : ContinuousOn J (Icc (t-r) t) := (conductor_time_integral_continuous ho hb
    (show ContinuousOn (fun q : ℝ × E 5 => ‖gradient (fun y => U (q.1,y)) q.2‖^2) S from
      fun q hq => (uc _ hq).continuousWithinAt)).mono hsub
  have hF (s) : 0 ≤ F s := integral_nonneg (fun x => Real.rpow_nonneg (hpos (s,x)).le _)
  have hJ (s) : 0 ≤ J s := integral_nonneg (fun x => sq_nonneg _)
  have tgap : t-r < t-r' := sub_lt_sub_left hrr t
  have gap : (t-r')-(t-r) = r-r' := by ring
  have tsob (s : ℝ) (hs' : s ∈ Icc (t-r') t) : H s ≤ K*(F s)^(2/5:ℝ)*(F s+J s) := by
    have hst := hsub (Icc_subset_Icc tgap.le le_rfl hs')
    have su (x : E 5) (hx : x ∈ closure G) : ContDiffAt ℝ 1 (fun y => U (s,y)) x :=
      (ui (s,x) ⟨hst,hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)
    have h := hs su (fun x => Real.rpow_pos_of_pos (hpos (s,x)) _)
    have sqp (x) : (U (s,x))^2 = (R (s,x))^p := by
      dsimp only [U]; rw [←Real.rpow_two,←Real.rpow_mul (hpos (s,x)).le]; congr 1; ring
    have rp (x) : (U (s,x))^(14/5:ℝ) = (R (s,x))^(p*(7/5:ℝ)) := by
      dsimp only [U]; rw [←Real.rpow_mul (hpos (s,x)).le]; congr 1; ring
    simpa only [sqp,rp,F,H,J] using h
  have gain := differential_parabolic_power_gain tgap (sub_le_self t h') (by rw [gap]; linarith only [hr,h'])
    hθ hK.le hM hp Fc Jc Hc hF hJ (fun s hz => (energy p hp s (openSub hz)).1)
    (fun s hz => (energy p hp s (openSub hz)).2) tsob
  rw [gap] at gain
  have cc : 0 ≤ C*(p^8+(r-r')⁻¹) := mul_nonneg hC.le (add_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hrr.le)))
  have hnorm := moser_norm_gain_of_integral hb h' hrr.le hr hp0 cc rc (fun x => (hpos x).le) gain
  have nextp : moserExponent (n+1) = p*(7/5:ℝ) := by dsimp only [p,moserExponent]; rw [pow_succ,mul_assoc]
  change lpNorm R (ENNReal.ofReal (moserExponent (n+1))) (volume.restrict (moserCylinder G t r')) ≤
    (C*(p^8+(r-r')⁻¹))^(p⁻¹)*lpNorm R (ENNReal.ofReal p) (volume.restrict (moserCylinder G t r))
  rw [nextp]
  exact hnorm

end Cowling
