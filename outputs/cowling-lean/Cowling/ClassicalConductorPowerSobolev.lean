module

public import Cowling.ClassicalConductorSobolev

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling
open Weak

/-- The fixed five-dimensional conductor admits a Sobolev estimate with the
square-integrable gradient and the exponent ten thirds. The scalar may have a
nonzero trace on any component of the wall. -/
theorem conductor_sobolev_two_positive {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (wall : SmoothBoundary G) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E 5 → ℝ}, ContDiff ℝ 1 u → (∀ x, 0 < u x) →
      (∫ x in G, (u x)^(10/3:ℝ))^(3/5:ℝ) ≤
        K*((∫ x in G, (u x)^2)+(∫ x in G, ‖gradient u x‖^2)) := by
  obtain ⟨S,hS,bound⟩ := conductor_sobolev_one ho hb wall
  let k : ℝ := 8/3
  refine ⟨(S*(1+k))^2,sq_pos_of_pos (mul_pos hS (by norm_num [k])),?_⟩
  intro u hu hpos
  let v := fun x => (u x)^(5/3:ℝ)
  let F := fun x => (u x)^k
  let g := fun x => ‖gradient u x‖
  let I := ∫ x in G, (u x)^(10/3:ℝ)
  let E₀ := ∫ x in G, (u x)^2
  let J := ∫ x in G, (g x)^2
  have hI : 0 ≤ I := integral_nonneg (fun x => Real.rpow_nonneg (hpos x).le _)
  have hE : 0 ≤ E₀ := integral_nonneg (fun x => sq_nonneg _)
  have hJ : 0 ≤ J := integral_nonneg (fun x => sq_nonneg _)
  have hF : ContDiff ℝ 1 F := hu.rpow_const_of_ne (fun x => (hpos x).ne')
  have hv : Continuous v := (Real.continuous_rpow_const (by norm_num : 0 ≤ (5/3:ℝ))).comp hu.continuous
  have hg : Continuous g := (cartesian_gradient_continuous hu).norm
  have hFpow (x) : (F x)^(5/4:ℝ) = (u x)^(10/3:ℝ) := by
    dsimp only [F,k]; rw [←Real.rpow_mul (hpos x).le]; norm_num
  have hvpow (x) : (v x)^2 = (u x)^(10/3:ℝ) := by
    dsimp only [v]; rw [←Real.rpow_two,←Real.rpow_mul (hpos x).le]; norm_num
  have hfval (x) : F x = v x*u x := by
    dsimp only [F,v,k]; rw [←Real.rpow_add_one (hpos x).ne']; norm_num
  have hgrad (x) : ‖gradient F x‖ = k*(v x*g x) := by
    have d := Real.hasDerivAt_rpow_const (p := k) (Or.inl (hpos x).ne')
    change ‖gradient ((fun r : ℝ => r^k) ∘ u) x‖ = _
    rw [cartesian_gradient_scalar_chain (hu.differentiable (by decide) x) d,norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by norm_num [k]) (Real.rpow_nonneg (hpos x).le _))]
    simp only [show k-1=(5/3:ℝ) by norm_num [k],v,g,mul_assoc]
  have int {h : E 5 → ℝ} (hc : Continuous h) : IntegrableOn h G :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have mem {h : E 5 → ℝ} (hc : Continuous h) (p : ℝ≥0∞) : MemLp h p (volume.restrict G) :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mp (bounded_conductor_indicator_memLp ho hb hc p)
  have cs {h : E 5 → ℝ} (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) :
      (∫ x in G, v x*h x) ≤ Real.sqrt I * Real.sqrt (∫ x in G, (h x)^2) := by
    have z := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict G) Real.HolderConjugate.two_two
      (f := v) (g := h) (ae_of_all _ fun x => Real.rpow_nonneg (hpos x).le _)
      (ae_of_all _ hn) (mem hv _) (mem hc _)
    simpa only [Real.rpow_two,hvpow,←Real.sqrt_eq_rpow,I] using z
  have hc := bound hF (fun x => Real.rpow_nonneg (hpos x).le k)
  simp only [hFpow] at hc
  simp only [hfval,hgrad] at hc
  have h₁ : IntegrableOn (fun x => v x*u x) G := int (hv.mul hu.continuous)
  have h₂ : IntegrableOn (fun x => v x*g x) G := int (hv.mul hg)
  rw [integral_add h₁ (h₂.const_mul k),integral_const_mul] at hc
  have cs₁ := cs hu.continuous (fun x => (hpos x).le)
  have cs₂ := cs hg (fun x => norm_nonneg _)
  have hsum : (∫ x in G, v x*u x)+k*(∫ x in G, v x*g x) ≤
      Real.sqrt I*((1+k)*Real.sqrt (E₀+J)) := by
    have hleft := cs₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hJ : E₀ ≤ E₀+J)) (Real.sqrt_nonneg _))
    have hright := cs₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left hE : J ≤ E₀+J)) (Real.sqrt_nonneg _))
    exact (add_le_add hleft (mul_le_mul_of_nonneg_left hright (by norm_num [k]))).trans_eq (by ring)
  have hcancel : I^(3/10:ℝ) ≤ (S*(1+k))*Real.sqrt (E₀+J) := by
    rcases eq_or_lt_of_le hI with hzero|hposI
    · rw [←hzero,Real.zero_rpow (by norm_num : (3/10:ℝ) ≠ 0)]
      positivity
    · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hposI)
      calc I^(3/10:ℝ)*Real.sqrt I = I^(4/5:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hposI]; norm_num
           _ ≤ S*(Real.sqrt I*((1+k)*Real.sqrt (E₀+J))) := hc.trans (mul_le_mul_of_nonneg_left hsum hS.le)
           _ = _ := by ring
  calc I^(3/5:ℝ) = (I^(3/10:ℝ))^2 := by rw [←Real.rpow_two,←Real.rpow_mul hI]; norm_num
       _ ≤ ((S*(1+k))*Real.sqrt (E₀+J))^2 := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hcancel 2
       _ = _ := by rw [mul_pow,Real.sq_sqrt (add_nonneg hE hJ)]

/-- The bulk Sobolev inequality depends only on the conductor-side scalar and
its gradient. Local classical regularity up to each wall is sufficient. -/
theorem conductor_local_sobolev_two {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (wall : SmoothBoundary G) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E 5 → ℝ}, (∀ x ∈ closure G, ContDiffAt ℝ 1 u x) →
      (∀ x ∈ closure G, 0 < u x) →
      (∫ x in G, (u x)^(10/3:ℝ))^(3/5:ℝ) ≤ K*((∫ x in G, (u x)^2)+(∫ x in G, ‖gradient u x‖^2)) := by
  obtain ⟨K,hK,hs⟩ := conductor_sobolev_two_positive ho hb wall
  refine ⟨K,hK,?_⟩
  intro u hu hpos
  let l := fun x => Real.log (u x)
  have hl (x) (hx : x ∈ closure G) : ContDiffAt ℝ 1 l x := (hu x hx).log (hpos x hx).ne'
  obtain ⟨v,hv,he⟩ := compact_smooth_side_representative (S := univ) hb.isCompact_closure
    (fun x hx => (show SmoothSideAt 1 l univ x from ⟨l,hl x hx,EventuallyEq.rfl⟩))
  let U := fun x => Real.exp (v x)
  have hU : ContDiff ℝ 1 U := hv.exp
  have ev (x) (hx : x ∈ G) : U =ᶠ[𝓝 x] u := by
    have eq : v =ᶠ[𝓝 x] l := by simpa only [nhdsWithin_univ] using he x (subset_closure hx)
    filter_upwards [eq,ho.mem_nhds hx] with y hy hyG
    change Real.exp (v y) = u y
    rw [hy,show l y = Real.log (u y) from rfl,Real.exp_log (hpos y (subset_closure hyG))]
  have eg (x) (hx : x ∈ G) : gradient U x = gradient u x :=
    (InnerProductSpace.toDual ℝ (E 5)).injective (by rw [cartesian_gradient_dual,cartesian_gradient_dual,(ev x hx).fderiv_eq])
  have h := hs hU (fun x => Real.exp_pos _)
  rw [setIntegral_congr_fun ho.measurableSet (fun x hx => congrArg (fun r : ℝ => r^(10/3:ℝ)) (ev x hx).eq_of_nhds),
    setIntegral_congr_fun ho.measurableSet (fun x hx => congrArg (fun r : ℝ => r^2) (ev x hx).eq_of_nhds),
    setIntegral_congr_fun ho.measurableSet (fun x hx => congrArg (fun v : E 5 => ‖v‖^2) (eg x hx))] at h
  exact h

end Cowling
