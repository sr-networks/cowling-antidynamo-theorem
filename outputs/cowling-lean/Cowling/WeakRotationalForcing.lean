module
public import Cowling.WeakToroidalRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The bulk forcing is the meridional field paired with the weak gradient of angular velocity. -/
def rotationSource (m : Field) (g : E 3 → E 3) (x : E 3) := inner ℝ (m x) (g x)

/-- This weak flux uses the conductor volume and the negative sign for a unit cavity test.
It has the same three-dimensional normalization as the magnetic cavity moment. -/
def rotationNode (G : Set (E 3)) (Ω : E 3 → ℝ) (g : E 3 → E 3) (m : Field) (χ : Test ℝ) : ℝ :=
  -(∫ x in G, inner ℝ (m x) (Ω x • gradient χ x + χ x • g x))

theorem bounded_region_norm_integral {G : Set (E 3)} (hG : MeasurableSet G) (hb : Bornology.IsBounded G) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ m : Field, IntegrableOn (fun x => ‖m x‖) G ∧
      (∫ x in G, ‖m x‖) ≤ V*‖m‖ := by
  let e : E 3 := !₂[0,0,1]
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [norm3_sq,e]
  have hi := memLp_indicator_const (μ := volume) 2 hG.nullMeasurableSet e (Or.inr hb.measure_lt_top.ne)
  let v : Field := hi.toLp _
  let : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine ⟨‖v‖,norm_nonneg _,?_⟩
  intro m
  refine ⟨((Lp.memLp m).restrict G).norm.integrable (by norm_num),?_⟩
  have h : (∫ x in G, ‖m x‖) = ∫ x, ‖v x‖*‖m x‖ := by
    rw [←integral_indicator hG]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    change v x = _ at hx
    by_cases hG : x ∈ G <;> simp [hx,hG,he]
  exact h.trans_le (field_norm_product_integral_le v m)

theorem conductor_norm_integral_bound {G : Set (E 3)} (geo : Geometry G) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ m : Field, IntegrableOn (fun x => ‖m x‖) G ∧
      (∫ x in G, ‖m x‖) ≤ V*‖m‖ :=
  bounded_region_norm_integral geo.isOpen.measurableSet geo.bounded

theorem rotation_cutoff_bound (χ : Test ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x, |χ x|+‖gradient χ x‖ ≤ Q := by
  obtain ⟨U,hu,hU⟩ := (χ.hasCompactSupport.isCompact_range χ.contDiff.continuous).isBounded.exists_pos_norm_le
  let X := gradTest χ
  obtain ⟨V,hv,hV⟩ := (X.hasCompactSupport.isCompact_range X.contDiff.continuous).isBounded.exists_pos_norm_le
  exact ⟨U+V,add_nonneg hu.le hv.le,fun x => add_le_add (hU _ (mem_range_self x)) (hV _ (mem_range_self x))⟩

theorem rotation_integral_estimate {G : Set (E 3)} {h : E 3 → E 3} (m : Field) {C : ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict G)) (hb : ∀ᵐ x ∂volume.restrict G, ‖h x‖ ≤ C)
    (hi : IntegrableOn (fun x => ‖m x‖) G) :
    IntegrableOn (rotationSource m h) G ∧
      (∫ x in G, |rotationSource m h x|) ≤ C*(∫ x in G, ‖m x‖) := by
  have ha : ∀ᵐ x ∂volume.restrict G, |rotationSource m h x| ≤ C*‖m x‖ := by
    filter_upwards [hb] with x hx
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hf : IntegrableOn (rotationSource m h) G := (hi.const_mul C).mono' (((Lp.memLp m).restrict G).aestronglyMeasurable.inner hm) ha
  exact ⟨hf,(integral_mono_ae hf.abs (hi.const_mul C) ha).trans_eq (integral_const_mul _ _)⟩

/-- The conductor and every signed cavity forcing are bounded together by the
physical meridional energy norm. The constant precedes all coefficient and field choices. -/
theorem rotation_forcing_bound {G : Set (E 3)} (geo : Geometry G) {ι : Type*} [Fintype ι]
    (χ : ι → Test ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 ≤ L → ∀ (Ω : E 3 → ℝ) (g : E 3 → E 3),
      AEStronglyMeasurable Ω (volume.restrict G) → AEStronglyMeasurable g (volume.restrict G) →
      (∀ᵐ x ∂volume.restrict G, |Ω x| ≤ L) → (∀ᵐ x ∂volume.restrict G, ‖g x‖ ≤ L) →
      ∀ m : Field, IntegrableOn (rotationSource m g) G ∧
        (∫ x in G, |rotationSource m g x|)+∑ j, |rotationNode G Ω g m (χ j)| ≤ C*L*‖m‖ := by
  classical
  obtain ⟨V,hV,hv⟩ := conductor_norm_integral_bound geo
  choose Q hQ hq using fun j => rotation_cutoff_bound (χ j)
  have hsum : 0 ≤ ∑ j, Q j := Finset.sum_nonneg (fun j _ => hQ j)
  refine ⟨(1+∑ j, Q j)*V,by positivity,?_⟩
  intro L hL Ω g hΩ hg hb hd m
  obtain ⟨hi,hiV⟩ := hv m
  obtain ⟨hf,hfV⟩ := rotation_integral_estimate m hg hd hi
  let M := ∫ x in G, ‖m x‖
  have node (j : ι) : |rotationNode G Ω g m (χ j)| ≤ Q j*(L*M) := by
    let H := fun x => Ω x • gradient (χ j) x + χ j x • g x
    have hH : AEStronglyMeasurable H (volume.restrict G) :=
      (hΩ.smul (gradTest (χ j)).contDiff.continuous.aestronglyMeasurable).add ((χ j).contDiff.continuous.aestronglyMeasurable.smul hg)
    have hHB : ∀ᵐ x ∂volume.restrict G, ‖H x‖ ≤ Q j*L := by
      filter_upwards [hb,hd] with x hx hy
      apply (norm_add_le _ _).trans
      simp only [norm_smul,Real.norm_eq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (gradient (χ j) x)),
        mul_le_mul_of_nonneg_left hy (abs_nonneg (χ j x)),mul_le_mul_of_nonneg_right (hq j x) hL]
    rw [rotationNode,abs_neg]
    exact abs_integral_le_integral_abs.trans (((rotation_integral_estimate m hH hHB hi).2).trans_eq (mul_assoc _ _ _))
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => node j)
  rw [←Finset.sum_mul] at hs
  have ha := add_le_add hfV hs
  refine ⟨hf,?_⟩
  calc
    _ ≤ L*M+(∑ j, Q j)*(L*M) := ha
    _ = ((1+∑ j, Q j)*L)*M := by ring
    _ ≤ _ := by
      have hz : 0 ≤ (1+∑ j, Q j)*L := by positivity
      have h := mul_le_mul_of_nonneg_left hiV hz
      dsimp only [M]; convert h using 1; ring

/-- A time slice records the distributional angular-velocity gradient furnished by
coefficient admissibility in the open conductor. -/
structure RotationSlice (G : Set (E 3)) (Ω : E 3 → ℝ) (g : E 3 → E 3) (L : ℝ) : Prop where
  value_measurable : AEStronglyMeasurable Ω (volume.restrict G)
  grad_measurable : AEStronglyMeasurable g (volume.restrict G)
  value_bound : ∀ᵐ x ∂volume.restrict G, |Ω x| ≤ L
  grad_bound : ∀ᵐ x ∂volume.restrict G, ‖g x‖ ≤ L
  parts : ∀ φ : Test ℝ, tsupport (φ : E 3 → ℝ) ⊆ G → ∀ i : Fin 3,
    (∫ x in G, Ω x*spatialPartial i φ x) = -(∫ x in G, g x i*φ x)

theorem admissible_rotation_slices {G : Set (E 3)} {c : Coefficients} {η₀ η₁ L : ℝ}
    (hc : Admissible G c η₀ η₁ L) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ g, RotationSlice G (fun x => c.omega (t,x)) g L := by
  filter_upwards [hc.2.2.2.1.1.prodMk_left,hc.2.2.2.2.2.1,hc.2.2.2.2.2.2] with t hm hd hb
  obtain ⟨g,hg,hb',hp⟩ := hd
  exact ⟨g,hm,hg,hb.mono (fun _ h => h.2.2.2.2),hb',hp⟩

theorem smooth_rotation_parts {G : Set (E 3)} {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ}
    (sl : RotationSlice G Ω g L) (φ : Test ℝ) (hφ : tsupport (φ : E 3 → ℝ) ⊆ G)
    {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, divergence f x = 0) :
    (∫ x in G, inner ℝ (f x) (Ω x • gradient φ x + φ x • g x)) = 0 := by
  let F := fun (i : Fin 3) (x : E 3) => f x i
  have hF i : ContDiff ℝ ∞ (F i) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp hf
  let X := fun i : Fin 3 => (⟨fun x => φ x*F i x,φ.contDiff.mul (hF i),φ.hasCompactSupport.mul_right,subset_univ _⟩ : Test ℝ)
  have hX i : tsupport (X i : E 3 → ℝ) ⊆ G := tsupport_mul_subset_left.trans hφ
  let q := fun (i : Fin 3) (x : E 3) => Ω x*spatialPartial i (X i) x+g x i*X i x
  have hq (i) : IntegrableOn (fun x => Ω x*spatialPartial i (X i) x) G ∧ IntegrableOn (fun x => g x i*X i x) G := by
    have htest (u : Test ℝ) : IntegrableOn (u : E 3 → ℝ) G :=
      (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport).integrableOn
    refine ⟨(htest (partialTest i (X i))).bdd_mul sl.value_measurable sl.value_bound,(htest (X i)).bdd_mul (c := L) ?_ ?_⟩
    · exact (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable sl.grad_measurable
    · exact sl.grad_bound.mono (fun x h => (PiLp.norm_apply_le (g x) i).trans h)
  have he (x : E 3) : inner ℝ (f x) (Ω x • gradient φ x + φ x • g x) = ∑ i, q i x := by
    have hpartial (i : Fin 3) : spatialPartial i (X i) x =
        spatialPartial i φ x*F i x+φ x*spatialPartial i (F i) x :=
      (partial_mul (φ.contDiff.differentiable (by simp) x) ((hF i).differentiable (by simp) x) i).trans (by ring)
    have hz := hd x
    change ∑ i, spatialPartial i (F i) x = 0 at hz
    simp only [inner_add_right,real_inner_smul_right,inner_eq_dot,dot,gradient,q,hpartial,Fin.sum_univ_three] at *
    change _ = Ω x*(_*F 0 x+_*(spatialPartial 0 (F 0) x))+g x 0*(φ x*F 0 x)+
      (Ω x*(_*F 1 x+_*(spatialPartial 1 (F 1) x))+g x 1*(φ x*F 1 x))+
      (Ω x*(_*F 2 x+_*(spatialPartial 2 (F 2) x))+g x 2*(φ x*F 2 x))
    dsimp [F] at *
    linear_combination -(Ω x*φ x)*hz
  have hqi (i) : IntegrableOn (q i) G := (hq i).1.add (hq i).2
  rw [show (fun x => inner ℝ (f x) (Ω x • gradient φ x + φ x • g x)) = fun x => ∑ i, q i x from funext he,
    integral_finsetSum _ (fun i _ => hqi i)]
  exact Finset.sum_eq_zero (fun i _ => by
    dsimp only [q]; rw [integral_add (hq i).1 (hq i).2,sl.parts (X i) (hX i),neg_add_cancel])

/-- A solenoidal physical field annihilates the weak gradient of the product of
angular velocity and any smooth scalar supported strictly inside the conductor. -/
theorem rotationNode_interior {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L)
    (m : Field) (hm : Solenoidal m) (φ : Test ℝ) (hφ : tsupport (φ : E 3 → ℝ) ⊆ G) :
    rotationNode G Ω g m φ = 0 := by
  let H := fun x => Ω x • gradient φ x + φ x • g x
  obtain ⟨Q,_,hQ⟩ := rotation_cutoff_bound φ
  have hL : 0 ≤ L := by
    obtain ⟨x,hx⟩ := geo.connected.nonempty
    have : NeZero (volume.restrict G) := ⟨fun h => (geo.isOpen.measure_pos volume ⟨x,hx⟩).ne' (Measure.restrict_eq_zero.mp h)⟩
    obtain ⟨x,hx⟩ := sl.grad_bound.exists
    exact (norm_nonneg _).trans hx
  have hH : AEStronglyMeasurable H (volume.restrict G) :=
    (sl.value_measurable.smul (gradTest φ).contDiff.continuous.aestronglyMeasurable).add
      (φ.contDiff.continuous.aestronglyMeasurable.smul sl.grad_measurable)
  have hb : ∀ᵐ x ∂volume.restrict G, ‖H x‖ ≤ Q*L := by
    filter_upwards [sl.value_bound,sl.grad_bound] with x hv hg
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right hv (norm_nonneg (gradient φ x)),
      mul_le_mul_of_nonneg_left hg (abs_nonneg (φ x)),mul_le_mul_of_nonneg_right (hQ x) hL]
  let : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact geo.bounded.measure_lt_top⟩
  have hi : MemLp (G.indicator H) 2 volume := (memLp_indicator_iff_restrict geo.isOpen.measurableSet.nullMeasurableSet).mpr
    (MemLp.of_bound hH (Q*L) hb)
  let v : Field := hi.toLp _
  have pair (b : Field) : inner ℝ v b = ∫ x in G, inner ℝ (b x) (H x) := by
    rw [real_inner_comm,L2.inner_def,←integral_indicator geo.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    change v x = _ at hx
    by_cases h : x ∈ G <;> simp [hx,h]
  have hker : m ∈ closure (((innerSL ℝ v).ker : Submodule ℝ Field) : Set Field) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨d,hd,happrox⟩ := smoothField_approximation_radius m (half_pos he)
    obtain ⟨κ,hκ,hK,hpos,hint,hsub,_⟩ := exists_radial_kernel d hd
    obtain ⟨hf,herr⟩ := happrox κ hκ hK hpos hint hsub
    refine ⟨hf.toLp _,?_,by rw [dist_comm,dist_eq_norm]; exact herr.trans_lt (half_lt_self he)⟩
    change inner ℝ v (hf.toLp _) = 0
    rw [pair]
    exact (integral_congr_ae ((ae_restrict_of_ae (s := G) hf.coeFn_toLp).mono
      (fun x hx => congrArg (fun y => inner ℝ y (H x)) hx))).trans
      (smooth_rotation_parts sl φ hφ
        (hK.contDiff_convolution_right _ ((Lp.memLp m).locallyIntegrable (by norm_num)) hκ)
        (convolution_solenoidal m hm hκ hK))
  rw [(innerSL ℝ v).isClosed_ker.closure_eq] at hker
  change inner ℝ v m = 0 at hker
  rw [rotationNode,neg_eq_zero]
  exact (pair m).symm.trans hker

end Cowling.Weak
