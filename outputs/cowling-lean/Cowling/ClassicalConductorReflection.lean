module

public import Cowling.ClassicalVacuumVolumeCollar

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The displacement vanishes on the wall. On the vacuum side, each
displacement between one and three times its size samples the closed
conductor wherever the cutoff is supported. -/
structure ConductorReflection {n : ℕ} (G : Set (E n)) where
  shift : E n → E n
  cut : E n → ℝ
  shift_smooth : ContDiff ℝ ∞ shift
  cut_smooth : ContDiff ℝ ∞ cut
  cut_compact : HasCompactSupport cut
  shift_wall : ∀ x ∈ frontier G, shift x = 0
  cut_wall : ∀ x ∈ frontier G, cut =ᶠ[𝓝 x] fun _ => 1
  sample : ∀ x ∈ tsupport cut, x ∉ G → ∀ j ∈ Icc (1:ℝ) 3, x - j • shift x ∈ closure G

/-- A uniform inward slope persists along short straight segments
from the exterior collar of a compact regular wall. -/
theorem RegularWallFunction.inward_segments {n : ℕ} {G K : Set (E n)} (ρ : RegularWallFunction G)
    (hK : IsCompact K) (hfar : ∀ x ∉ K, ρ.value x = 1) :
    ∃ (b : E n → E n) (δ : ℝ), ContDiff ℝ ∞ b ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ x, 0 ≤ ρ.value x → ρ.value x ≤ δ → ∀ s ∈ Icc (0:ℝ) (3*ρ.value x),
        ρ.value (x-s • b x) ≤ ρ.value x-s := by
  obtain ⟨m,hm,hgrad⟩ := ρ.compact_gradient_collar hK
  let k := 2/m^2
  let b (x : E n) := k • gradient ρ.value x
  have hk : 0 < k := by dsimp [k]; positivity
  have hb : ContDiff ℝ ∞ b := (cartesian_gradient_smooth ρ.smooth).const_smul k
  let J (p : E n × ℝ) := fderiv ℝ ρ.value (p.1-p.2 • b p.1) (b p.1)
  have hJ : Continuous J := ((ρ.smooth.continuous_fderiv (by simp)).comp
    (continuous_fst.sub (continuous_snd.smul (hb.continuous.comp continuous_fst)))).clm_apply
    (hb.continuous.comp continuous_fst)
  have hwall (x : E n) (hx : x ∈ K) (h0 : ρ.value x = 0) : 2 ≤ J (x,0) := by
    have h := hgrad x hx (by simpa only [h0,abs_zero] using hm.le)
    have he : k*m^2 = 2 := div_mul_cancel₀ 2 (ne_of_gt (sq_pos_of_pos hm))
    calc
      2 = k*m^2 := he.symm
      _ ≤ k*‖gradient ρ.value x‖^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hm.le (norm_nonneg _)).2 h) hk.le
      _ = J (x,0) := by
        simp only [J,zero_smul,sub_zero,b,← cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,
          real_inner_smul_right,real_inner_self_eq_norm_sq]
  let B := (K ×ˢ Icc (0:ℝ) 1) ∩ {p | J p ≤ 1}
  have hB : IsCompact B := (hK.prod isCompact_Icc).inter_right (isClosed_le hJ continuous_const)
  have hc : Continuous (fun p : E n × ℝ => |ρ.value p.1|+|p.2|) :=
    (ρ.smooth.continuous.comp continuous_fst).abs.add continuous_snd.abs
  have hpos (p : E n × ℝ) (hp : p ∈ B) : 0 < |ρ.value p.1|+|p.2| := by
    obtain ⟨x,s⟩ := p
    change 0 < |ρ.value x|+|s|
    rcases eq_or_ne (ρ.value x) 0 with h0|hn
    · rcases eq_or_ne s 0 with rfl|hs
      · exact False.elim ((show ¬ (2:ℝ) ≤ 1 by norm_num) ((hwall x hp.1.1 h0).trans hp.2))
      · simpa [h0] using abs_pos.mpr hs
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hn) (abs_nonneg _)
  obtain ⟨c,hcpos,hlo⟩ := hB.exists_forall_le' hc.continuousOn hpos
  let δ := min (1/4 : ℝ) (c/8)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd₁ : δ ≤ 1/4 := min_le_left ..
  have hdc : δ ≤ c/8 := min_le_right ..
  refine ⟨b,δ,hb,hd,hd₁,?_⟩
  intro x hx0 hxd
  have hxK : x ∈ K := by
    by_contra h
    rw [hfar x h] at hxd
    linarith only [hxd,hd₁]
  have hlarge (s : ℝ) (hs : s ∈ Icc 0 (3*ρ.value x)) : 1 ≤ J (x,s) := by
    by_contra! hn
    have hbad : (x,s) ∈ B := ⟨⟨hxK,hs.1,by linarith only [hs.2,hxd,hd₁]⟩,hn.le⟩
    have hbound : c ≤ |ρ.value x|+|s| := hlo (x,s) hbad
    rw [abs_of_nonneg hx0,abs_of_nonneg hs.1] at hbound
    linarith only [hbound,hs.2,hxd,hdc,hcpos]
  let f (s : ℝ) := ρ.value (x-s • b x)+s
  have hder (s : ℝ) : HasDerivAt f (1-J (x,s)) s := by
    have hline : HasDerivAt (fun u : ℝ => x-u • b x) (-(b x)) s := by
      simpa only [one_smul,Pi.sub_def,zero_sub] using (hasDerivAt_const s x).sub ((hasDerivAt_id' s).smul_const (b x))
    have hd := (((ρ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline).add (hasDerivAt_id' s))
    change HasDerivAt ((ρ.value ∘ fun u : ℝ => x-u • b x) + fun u => u) _ s
    simpa only [J,map_neg,sub_eq_neg_add] using hd
  have hmono : AntitoneOn f (Icc 0 (3*ρ.value x)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).differentiableAt.differentiableWithinAt)
      (fun s hs => (hder s).deriv ▸ sub_nonpos.mpr (hlarge s (interior_subset hs)))
  intro s hs
  have h := hmono (show (0:ℝ) ∈ Icc 0 (3*ρ.value x) from ⟨le_rfl,by linarith⟩) hs hs.1
  simpa only [f,zero_smul,sub_zero,add_zero,le_sub_iff_add_le] using h

/-- Every bounded smooth conductor has one compactly supported sampling
collar that works for all coefficient fields and every time. -/
theorem smooth_conductor_reflection {n : ℕ} {G : Set (E n)}
    (ho : IsOpen G) (hw : SmoothBoundary G) (hb : Bornology.IsBounded G) :
    Nonempty (ConductorReflection G) := by
  obtain ⟨ρ,K,hK,hfar⟩ := smooth_wall_defining_function_at_infinity ho hw hb
  obtain ⟨b,δ,hb',hδ,hδ₁,hseg⟩ := ρ.inward_segments hK hfar
  let β : ContDiffBump (0 : ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let χ (x : E n) := β (ρ.value x)
  have hsupp : tsupport χ ⊆ {x | |ρ.value x| ≤ δ} := by
    apply closure_minimal _ (isClosed_le ρ.smooth.continuous.abs continuous_const)
    intro x hx
    have h : ρ.value x ∈ ball (0:ℝ) δ := by
      change ρ.value x ∈ ball (0:ℝ) β.rOut
      rw [←β.support_eq]
      exact hx
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at h
    exact h.le
  have hcompact : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) (fun x hx => by
    by_contra hn
    have h : |ρ.value x| ≤ δ := hsupp hx
    rw [hfar x hn,abs_one] at h
    linarith only [h,hδ₁])
  refine ⟨⟨fun x => ρ.value x • b x,χ,ρ.smooth.smul hb',β.contDiff.comp ρ.smooth,hcompact,?_,?_,?_⟩⟩
  · intro x hx
    simp [(ρ.wall x).mp hx]
  · intro x hx
    have he : ∀ᶠ y in 𝓝 x, ρ.value y ∈ ball (0:ℝ) β.rIn :=
      ρ.smooth.continuous.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (by rw [(ρ.wall x).mp hx]; exact mem_ball_self β.rIn_pos))
    exact he.mono (fun y hy => β.one_of_mem_closedBall (ball_subset_closedBall hy))
  · intro x hx hout j hj
    have hn : 0 ≤ ρ.value x := le_of_not_gt (fun h => hout ((ρ.inside x).mpr h))
    have hd : ρ.value x ≤ δ := (le_abs_self _).trans (hsupp hx)
    have h1 := mul_le_mul_of_nonneg_right hj.1 hn
    have h3 := mul_le_mul_of_nonneg_right hj.2 hn
    have h := hseg x hn hd (j*ρ.value x) ⟨mul_nonneg (le_trans zero_le_one hj.1) hn,h3⟩
    apply (ρ.closed_inside ho _).mpr
    rw [smul_smul]
    linarith only [h,h1]

end Cowling
