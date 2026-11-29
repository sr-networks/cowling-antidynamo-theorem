module

public import Cowling.ClassicalCoefficientBounds

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A coordinate bound controls the five-dimensional Euclidean norm. -/
theorem lifted_norm_of_coordinate_bound {z : E 5} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |z i| ≤ K) : ‖z‖ ≤ 5*K := by
  have H : ‖z‖^2 ≤ 5*K^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 5, (z i)^2 ≤ ∑ _ : Fin 5, K^2 := Finset.sum_le_sum (fun i _ => by
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
         _ = 5*K^2 := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hK)).mp
  nlinarith only [H,sq_nonneg K]

/-- The admissible points for a fixed coordinate bound form a closed set. -/
theorem coordinate_bound_closed {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (k : ℝ) :
    IsClosed {x | CoordinateC2BoundAt f x k} := by
  have hp (i : Fin n) : ContDiff ℝ 1 (spatialPartial i f) :=
    (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hpp (i j : Fin n) : Continuous (spatialPartial i (spatialPartial j f)) :=
    ((hp j).continuous_fderiv (by decide)).clm_apply continuous_const
  simp only [CoordinateC2BoundAt,ofPred_and,ofPred_forall]
  exact (isClosed_le hf.continuous.abs continuous_const).inter ((isClosed_iInter (fun i => isClosed_le (hp i).continuous.abs continuous_const)).inter
    (isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_le (hpp i j).abs continuous_const))))

/-- The three sampled values and their first two derivatives enter
linearly with the absolute extrapolation coefficients. -/
theorem coordinate_bound_three_term {n : ℕ} {a b c : E n → ℝ} {x : E n} {A B C : ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c)
    (hA : CoordinateC2BoundAt a x A) (hB : CoordinateC2BoundAt b x B) (hC : CoordinateC2BoundAt c x C) :
    CoordinateC2BoundAt (wallThreeTerm a b c) x (3*A+3*B+C) := by
  have bound {u v w : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) (hw : |w| ≤ C) : |3*u-3*v+w| ≤ 3*A+3*B+C := by
    calc |3*u-3*v+w| ≤ |3*u-3*v|+|w| := abs_add_le ..
         _ ≤ (|3*u|+|3*v|)+C := add_le_add (abs_sub _ _) hw
         _ ≤ _ := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]; linarith only [hu,hv]
  have dp {u v w : E n → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (i : Fin n) :
      spatialPartial i (wallThreeTerm u v w) = wallThreeTerm (spatialPartial i u) (spatialPartial i v) (spatialPartial i w) := by
    funext z
    unfold spatialPartial
    rw [wall_three_term_differential hu hv hw]
    rfl
  have first := dp (ha.differentiable (by decide)) (hb.differentiable (by decide)) (hc.differentiable (by decide))
  have reg {u : E n → ℝ} (hu : ContDiff ℝ 2 u) (j : Fin n) : Differentiable ℝ (spatialPartial j u) :=
    ((hu.fderiv_right (m := 1) (by decide)).clm_apply (contDiff_const (c := EuclideanSpace.single j 1))).differentiable (by decide)
  refine ⟨bound hA.1 hB.1 hC.1,?_,?_⟩
  · intro i
    rw [first]
    exact bound (hA.2.1 i) (hB.2.1 i) (hC.2.1 i)
  · intro i j
    rw [first,dp (reg ha j) (reg hb j) (reg hc j)]
    exact bound (hA.2.2 i j) (hB.2.2 i j) (hC.2.2 i j)

/-- The product estimate includes all four terms of a mixed second derivative. -/
theorem coordinate_bound_product_at {n : ℕ} {f g : E n → ℝ} {x : E n} {k l : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hF : CoordinateC2BoundAt f x k) (hG : CoordinateC2BoundAt g x l) :
    CoordinateC2BoundAt (fun y => f y*g y) x (4*k*l) := by
  have hk := (abs_nonneg _).trans hF.1
  have hl := (abs_nonneg _).trans hG.1
  have prod {a b : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ l) : |a*b| ≤ k*l := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hk
  have rev {a b : ℝ} (ha : |a| ≤ l) (hb : |b| ≤ k) : |a*b| ≤ k*l := mul_comm b a ▸ prod hb ha
  have sum {a b : ℝ} (ha : |a| ≤ k*l) (hb : |b| ≤ k*l) : |a+b| ≤ k*l+k*l :=
    (abs_add_le _ _).trans (add_le_add ha hb)
  have df := hf.differentiableAt (by decide)
  have dg := hg.differentiableAt (by decide)
  have he (j : Fin n) : spatialPartial j (fun y => f y*g y) =ᶠ[𝓝 x] fun y => f y*spatialPartial j g y+g y*spatialPartial j f y :=
    ((hf.eventually (by decide)).and (hg.eventually (by decide))).mono (fun _ h =>
      cartesian_partial_mul (h.1.differentiableAt (by decide)) (h.2.differentiableAt (by decide)) j)
  have hk₀ := mul_nonneg hk hl
  refine ⟨(prod hF.1 hG.1).trans (by linarith only [hk₀]),?_,?_⟩
  · intro i
    rw [(he i).eq_of_nhds]
    exact (sum (prod hF.1 (hG.2.1 i)) (rev hG.1 (hF.2.1 i))).trans (by linarith only [hk₀])
  · intro i j
    rw [(cartesian_partial_congr_near (he j) i).eq_of_nhds]
    have pf := (cartesian_partial_regular hf (m := 1) (by decide) j).differentiableAt_one
    have pg := (cartesian_partial_regular hg (m := 1) (by decide) j).differentiableAt_one
    have hadd {A B : E n → ℝ} (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
        spatialPartial i (fun y => A y+B y) x = spatialPartial i A x+spatialPartial i B x := by
      simp only [spatialPartial,fderiv_fun_add hA hB,add_apply]
    rw [hadd (A := fun y => f y*spatialPartial j g y) (B := fun y => g y*spatialPartial j f y)
      (df.mul pg) (dg.mul pf),cartesian_partial_mul df pg,cartesian_partial_mul dg pf]
    exact (abs_add_le _ _).trans ((add_le_add (sum (prod hF.1 (hG.2.2 i j)) (rev (hG.2.1 j) (hF.2.1 i)))
      (sum (rev hG.1 (hF.2.2 i j)) (prod (hF.2.1 j) (hG.2.1 i)))).trans (by ring_nf; rfl))

/-- The coordinate product bound applies in particular to globally twice continuously differentiable factors. -/
theorem coordinate_bound_product {n : ℕ} {f g : E n → ℝ} {x : E n} {k l : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hF : CoordinateC2BoundAt f x k) (hG : CoordinateC2BoundAt g x l) :
    CoordinateC2BoundAt (fun y => f y*g y) x (4*k*l) :=
  coordinate_bound_product_at hf.contDiffAt hg.contDiffAt hF hG

/-- A single extension on the fixed conductor preserves every interior
spatial coefficient bound up to one geometry-dependent factor. The factor
and the compact support work simultaneously for all times and coefficients. -/
theorem smooth_conductor_uniform_c2_extension {n : ℕ} {G : Set (E n)}
    (ho : IsOpen G) (hw : SmoothBoundary G) (hb : Bornology.IsBounded G) :
    ∃ (T : (E n → ℝ) → E n → ℝ) (K : Set (E n)) (C : ℝ), IsCompact K ∧ 1 ≤ C ∧
      ∀ {f : E n → ℝ} {k : ℝ}, 0 ≤ k → SpatialC2BoundOn f (closure G) k →
        EqOn (T f) f (closure G) ∧ tsupport (T f) ⊆ K ∧ SpatialC2BoundOn (T f) univ (C*k) := by
  obtain ⟨R⟩ := smooth_conductor_reflection ho hw hb
  have hcut : ContDiff ℝ 2 R.cut := R.cut_smooth.of_le (by simp)
  obtain ⟨M,hM,hm⟩ := compact_coordinate_jet_bound R.cut_compact hcut
  let r := wallSamplePoint R.shift
  have hr (j : ℝ) : ContDiff ℝ 2 (r j) := (wall_sample_smooth R.shift_smooth j).of_le (by simp)
  obtain ⟨A,hA,h₁⟩ := compact_coordinate_pullback R.cut_compact (hr 1)
  obtain ⟨B,hB,h₂⟩ := compact_coordinate_pullback R.cut_compact (hr 2)
  obtain ⟨D,hD,h₃⟩ := compact_coordinate_pullback R.cut_compact (hr 3)
  let L := 3*A+3*B+D
  let C := 4*M*L
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hA,hB,hD]
  have hC : 1 ≤ C := by
    have h := mul_le_mul hM hL zero_le_one (le_trans zero_le_one hM)
    dsimp [C]
    linarith only [h]
  refine ⟨R.extend,closure G ∪ tsupport R.cut,C,hb.isCompact_closure.union R.cut_compact,hC,?_⟩
  intro f k hk hf
  obtain ⟨hreg,heq,hsub⟩ := R.extend_spec ho hf.1
  refine ⟨heq,hsub,hreg,?_⟩
  have hinner (y : E n) (hy : y ∈ G) : CoordinateC2BoundAt (R.extend f) y (C*k) := by
    have h : CoordinateC2BoundAt f y k := hf.2 y (subset_closure hy)
    exact (h.mono (by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hk])).congr_near
      (mem_of_superset (ho.mem_nhds hy) (G.piecewise_eqOn f (R.exterior f)))
  intro x _
  by_cases hin : x ∈ closure G
  · exact (closure_minimal hinner (coordinate_bound_closed hreg (C*k))) hin
  have hg : R.extend f =ᶠ[𝓝 x] R.exterior f :=
    mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hin) (fun y hy => G.piecewise_eq_of_notMem f _ (fun h => hy (subset_closure h)))
  apply CoordinateC2BoundAt.congr_near _ hg
  by_cases hs : x ∈ tsupport R.cut
  · have hsamp (j : ℝ) (hj : j ∈ Icc (1:ℝ) 3) := R.sample x hs (fun h => hin (subset_closure h)) j hj
    have ha := h₁ hk hf x hs (hsamp 1 (by constructor <;> norm_num))
    have hb' := h₂ hk hf x hs (hsamp 2 (by constructor <;> norm_num))
    have hc := h₃ hk hf x hs (hsamp 3 (by constructor <;> norm_num))
    have hh : CoordinateC2BoundAt (wallExtrapolate R.shift f) x (L*k) := by
      rw [show L*k = 3*(A*k)+3*(B*k)+D*k by dsimp only [L]; ring]
      exact coordinate_bound_three_term (hf.1.comp (hr 1)) (hf.1.comp (hr 2)) (hf.1.comp (hr 3)) ha hb' hc
    have hE : ContDiff ℝ 2 (wallExtrapolate R.shift f) := wall_three_term_smooth (hf.1.comp (hr 1)) (hf.1.comp (hr 2)) (hf.1.comp (hr 3))
    rw [show C*k = 4*M*(L*k) by dsimp only [C]; ring]
    exact coordinate_bound_product hcut hE (hm x hs) hh
  · have he : R.exterior f =ᶠ[𝓝 x] fun _ => 0 := (notMem_tsupport_iff_eventuallyEq.mp hs).mono (fun y hy => by
      change R.cut y = 0 at hy
      simp only [ConductorReflection.exterior,hy,zero_mul])
    have hz : CoordinateC2BoundAt (fun _ : E n => 0) x (C*k) := by
      have e₀ (i : Fin n) : spatialPartial i (fun _ : E n => (0:ℝ)) = fun _ => 0 := by funext y; simp [spatialPartial]
      have h₀ := mul_nonneg (le_trans zero_le_one hC) hk
      exact ⟨by simpa only [abs_zero] using h₀,fun i => by simpa only [e₀,abs_zero] using h₀,
        fun i j => by simpa only [e₀,abs_zero] using h₀⟩
    exact hz.congr_near he

end Cowling
