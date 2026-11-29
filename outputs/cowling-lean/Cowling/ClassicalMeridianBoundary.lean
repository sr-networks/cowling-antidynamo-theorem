module

public import Cowling.ClassicalComponentSections

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Two differentiable scalar functions vanishing at zero have derivatives
with nonnegative product if their negative sublevel sets agree near zero. -/
theorem sublevel_derivative_product {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), f t < 0 ↔ g t < 0) : 0 ≤ a*b := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hf.tendsto_slope.mul hg.tendsto_slope)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht
  change 0 ≤ slope f 0 t*slope g 0 t
  rw [slope_def_field,slope_def_field,hf₀,hg₀,sub_zero,sub_zero,sub_zero,div_mul_div_comm]
  apply div_nonneg _ (mul_self_nonneg _)
  by_cases h : f t < 0
  · exact mul_nonneg_of_nonpos_of_nonpos h.le ((ht.mp h).le)
  · exact mul_nonneg (le_of_not_gt h) (le_of_not_gt (fun hg => h (ht.mpr hg)))

/-- At a meridian point, reflection in that plane preserves the component.
The normal-direction derivative of every regular wall defining function is
therefore zero. This includes points on the rotation axis. -/
theorem meridian_wall_transverse_derivative {G V : Set (E 3)} (geo : Geometry G)
    (hV : V ∈ vacuumComponents G) {p : E 2} {U : Set (E 3)} (hU : IsOpen U) (hp : meridianPhysical p ∈ U)
    {f : E 3 → ℝ} (hf : DifferentiableAt ℝ f (meridianPhysical p)) (hz : f (meridianPhysical p) = 0)
    (hside : ∀ y ∈ U, y ∈ V ↔ f y < 0) :
    fderiv ℝ f (meridianPhysical p) (cartesianBasis 1) = 0 := by
  let x := meridianPhysical p
  let v := cartesianBasis 1
  let L := fun t : ℝ => x+t • v
  let g := fun t => f (L t)
  have hL : HasDerivAt L v 0 := by
    simpa only [L,Pi.add_def,zero_add,one_smul] using ((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const v))
  have h₀ : L 0 = x := by simp [L]
  have hdiff : HasDerivAt g (fderiv ℝ f x v) 0 := by
    simpa only [g,Function.comp_def] using (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hL h₀.symm)
  have hneg : HasDerivAt (fun t => g (-t)) (-(fderiv ℝ f x v)) 0 := by
    simpa only [Function.comp_def,Pi.neg_apply,mul_neg_one] using
      (hdiff.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp : (0:ℝ) = (-(fun a : ℝ => a)) 0))
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), L t ∈ U := hL.continuousAt.eventually (h₀.symm ▸ hU.mem_nhds hp)
  have hflip (t : ℝ) : physicalMeridian (L t) = physicalMeridian (L (-t)) := by
    ext i
    fin_cases i <;> simp [physicalMeridian,radiusHeight,rhoSquared3,L,x,v,meridianPhysical,cartesianBasis,EuclideanSpace.single]
  have hsign : ∀ᶠ t in 𝓝 (0:ℝ), g t < 0 ↔ g (-t) < 0 := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [hnear,hn.eventually hnear] with t ht hu
    change f (L t) < 0 ↔ f (L (-t)) < 0
    rw [←hside _ ht,←hside _ hu,←component_at_meridian geo hV (L t),hflip,component_at_meridian geo hV]
  have hz' : g 0 = 0 := by simpa only [g,h₀] using hz
  have h := sublevel_derivative_product hdiff hneg hz' (by simpa only [neg_zero] using hz') hsign
  change fderiv ℝ f x v = 0
  nlinarith only [h,sq_nonneg (fderiv ℝ f x v)]

/-- The signed meridian of each vacuum component has a regular smooth planar
boundary. The restriction of a defining function retains a nonzero
derivative in the meridian plane. -/
theorem signed_section_smooth {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) :
    SmoothBoundary (signedMeridianSection V) := by
  let X := angleEmbedding 0
  have hX : meridianPhysical = X := meridian_physical_embedding
  intro p hp
  have hwall := meridian_physical_continuous.frontier_preimage_subset V hp
  obtain ⟨U,hU,hpU,f,hf,hz,hd,hside⟩ := physical_component_smooth geo hV _ hwall
  have hf' := (hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  let A := fderiv ℝ f (meridianPhysical p)
  have h₁ : A (cartesianBasis 1) = 0 := meridian_wall_transverse_derivative geo hV hU hpU hf' hz hside
  have hside' : ∀ y ∈ X ⁻¹' U, y ∈ signedMeridianSection V ↔ f (X y) < 0 :=
    fun y hy => by simpa only [signedMeridianSection,mem_preimage,hX] using hside (X y) hy
  have hdf : fderiv ℝ (f ∘ X) p = A.comp X := by
    rw [fderiv_comp p (hX ▸ hf') X.differentiableAt,X.hasFDerivAt.fderiv]
    simp only [A,hX]
  refine ⟨X ⁻¹' U,hU.preimage X.continuous,hX ▸ hpU,f ∘ X,
    hf.comp X.contDiff.contDiffOn (fun _ h => h),hX ▸ hz,?_,hside'⟩
  rw [hdf]
  intro hn
  have H (i : Fin 2) : A (X (EuclideanSpace.single i 1)) = 0 :=
    congrArg (fun L : E 2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hn
  have hx : X (EuclideanSpace.single 0 1) = cartesianBasis 0 := by
    ext i
    fin_cases i <;> simp [X,angle_embedding_apply,cartesianBasis,EuclideanSpace.single]
  have hz' : X (EuclideanSpace.single 1 1) = cartesianBasis 2 := by
    ext i
    fin_cases i <;> simp [X,angle_embedding_apply,cartesianBasis,EuclideanSpace.single]
  have h₀ := H 0
  have h₂ := H 1
  rw [hx] at h₀
  rw [hz'] at h₂
  apply hd
  apply ContinuousLinearMap.ext
  intro z
  change A z = 0
  simp [cartesian_linear_apply A z,Fin.sum_univ_three,h₀,h₁,h₂]

theorem off_axis_section_frontier {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    (ha : isToroidalCavity V) : frontier (positiveVacuumSection V) ⊆ frontier (signedMeridianSection V) := by
  let D := signedMeridianSection V
  have hS : IsOpen D := (vacuumComponent_open_disjoint hV).1.preimage meridian_physical_continuous
  have hP : IsOpen positiveMeridian := isOpen_lt continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous
  obtain ⟨δ,hδ,hgap⟩ := off_axis_section_gap geo hV ha
  intro p hp
  have hr : p ∈ positiveMeridian := hδ.trans_le (hgap p (frontier_subset_closure hp))
  change p ∈ frontier D
  rw [hS.frontier_eq]
  refine ⟨closure_mono (show positiveVacuumSection V ⊆ D from inter_subset_left) (frontier_subset_closure hp),?_⟩
  exact fun h => (((hS.inter hP).frontier_eq ▸ hp).2) ⟨h,hr⟩

theorem off_axis_section_smooth {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    (ha : isToroidalCavity V) : SmoothBoundary (positiveVacuumSection V) := by
  have hP : IsOpen positiveMeridian := isOpen_lt continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous
  obtain ⟨δ,hδ,hgap⟩ := off_axis_section_gap geo hV ha
  intro p hp
  have hr : p ∈ positiveMeridian := hδ.trans_le (hgap p (frontier_subset_closure hp))
  obtain ⟨U,hU,hpU,f,hf,hz,hd,hside⟩ := signed_section_smooth geo hV p (off_axis_section_frontier geo hV ha hp)
  exact ⟨U ∩ positiveMeridian,hU.inter hP,⟨hpU,hr⟩,f,hf.mono inter_subset_left,hz,hd,fun y hy => by
    simp only [positiveVacuumSection,mem_inter_iff,hy.2,and_true,hside y hy.1]⟩

end Cowling
