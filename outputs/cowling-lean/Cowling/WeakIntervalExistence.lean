module

public import Cowling.WeakInterval
public import Cowling.WeakIntervalFactor
public import Cowling.WeakEvolutionForm
public import Cowling.WeakEvolutionTrajectory

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

theorem emfPair_scale (G : Set (E 3)) (c : Coefficients) (w : ℝ → ℝ) (B J : ℝ → Field) (k : Field) (t : ℝ) :
    emfPair G c (fun r => w r • B r) (fun r => w r • J r) k t = w t*emfPair G c B J k t := by
  rw [emfPair,emfPair,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := G) (Lp.coeFn_smul (w t) (B t)),
    ae_restrict_of_ae (s := G) (Lp.coeFn_smul (w t) (J t))] with x hb hj
  change inner ℝ (crossFieldMap _ ((w t • B t) x)-c.eta (t,x) • (w t • J t) x) (k x) = _
  rw [hb,hj,Pi.smul_apply,Pi.smul_apply,map_smul,smul_comm (c.eta (t,x)) (w t),←smul_sub,real_inner_smul_left]
  rfl

/-- Every initial field in the magnetic closure of the global curl graph has a solution
of the original physical Faraday equation on any positive-length finite interval. -/
theorem interval_solution_exists {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {s T : ℝ} (hs : 0 ≤ s) (hT : s < T) {b : Field} (hb : b ∈ closure (range (graphMagnetic G))) :
    ∃ B J : ℝ → Field, B s = b ∧ IntervalSolution G c s T B J := by
  let μ := volume.restrict (Ioc s T)
  let j := graphMagnetic G
  let k := graphCurrent G
  obtain ⟨d,κ,hd,hκ,hform⟩ := faraday_evolution_form geo ha hM hL
  obtain ⟨A,hA,hrep⟩ := hform hc s T hs
  obtain ⟨u,Z,hZ,hZs,hZu,hac,hder⟩ := finite_variational_evolution j (graphMagnetic_injective G) hT A hκ hA hb
  let w := fun r => Real.exp (d*(r-s))
  have hw : ContDiff ℝ 1 w := by dsimp [w]; fun_prop
  let B := fun r => w r • Z r
  let J := fun r => w r • k (u r)
  have hJ : MemLp J 2 μ := exponential_interval_memLp hd.le (k.comp_memLp (p := 2) (μ := μ) u)
  refine ⟨B,J,by simp [B,w,hZs],hw.continuous.continuousOn.smul hZ,hJ,?_,?_⟩
  · filter_upwards [hZu] with r hr
    have hg := faradayGraph_pair (w r • u r)
    simpa only [B,J,hr,j,k,map_smul] using hg
  · intro b' k' hg l r hsl hlr hrT
    let q := faradayGraphTest hg
    let H := fun t => inner ℝ q (j.adjoint (Z t))
    let g := emfPair G c (fun t => j (u t)) (fun t => k (u t)) k'
    have hH (t) : H t = inner ℝ (Z t) b' := (j.adjoint_inner_right q (Z t)).trans (real_inner_comm ..)
    have hB (t) : inner ℝ (B t) b' = w t*H t := (real_inner_smul_left ..).trans (congrArg (fun z => w t*z) (hH t).symm)
    have hHac : AbsolutelyContinuousOnInterval H s T := (innerSL ℝ q).lipschitzWith.comp_absolutelyContinuousOnInterval hac
    have hD : ∀ᵐ t ∂μ, HasDerivAt H (g t-d*H t) t := by
      filter_upwards [hder,hrep u,hZu] with t ht htA heq
      have h' := (innerSL ℝ q).hasFDerivAt.comp_hasDerivAt t ht
      change HasDerivAt H (inner ℝ q (-(A u t))) t at h'
      have ha' : inner ℝ (A u t) q = d*inner ℝ (j (u t)) b'-g t := htA q
      have hz : H t = inner ℝ (j (u t)) b' := (hH t).trans (congrArg (fun y => inner ℝ y b') heq)
      have h₁ : inner ℝ q (-(A u t)) = -inner ℝ (A u t) q := (inner_neg_right ..).trans (congrArg Neg.neg (real_inner_comm ..))
      have hval : inner ℝ q (-(A u t)) = g t-d*H t := h₁.trans ((congrArg Neg.neg ha').trans
        ((neg_sub ..).trans (congrArg (fun z => g t-d*z) hz.symm)))
      exact hval ▸ h'
    obtain ⟨hi,he⟩ := exponential_interval_balance hT.le hHac hD hsl hlr hrT
    have heq : emfPair G c B J k' =ᵐ[volume.restrict (Ioc l r)] fun t => w t*g t := by
      apply ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hsl hrT) (le_refl volume))
      filter_upwards [hZu] with t ht
      have hz : emfPair G c Z (fun z => k (u z)) k' t = g t :=
        congrArg (fun y : Field => emfPair G c (fun _ => y) (fun z => k (u z)) k' t) ht
      exact (emfPair_scale G c w Z (fun z => k (u z)) k' t).trans (congrArg (fun y => w t*y) hz)
    exact ⟨hi.congr heq.symm,((congrArg₂ (·-·) (hB r) (hB l)).trans he).trans (integral_congr_ae heq.symm)⟩

end Cowling.Weak
