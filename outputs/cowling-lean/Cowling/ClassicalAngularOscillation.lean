module

public import Cowling.ClassicalEnergy
public import Cowling.ClassicalCavityOscillation
public import Cowling.WeakConductorPaths

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- In a bounded connected conductor a uniform bound on changes over a
fixed positive distance controls the oscillation relative to one interior
point. The constant is independent of the scalar function. -/
theorem conductor_oscillation_from_local {G : Set (E 3)} (geo : Geometry G)
    {x₀ : E 3} (hx₀ : x₀ ∈ G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (K : ℝ), 0 ≤ K → ∀ f : E 3 → ℝ,
      (∀ x ∈ G, ∀ y ∈ G, dist x y < δ → |f x-f y| ≤ K) →
      ∀ x ∈ G, |f x-f x₀| ≤ D*K := by
  classical
  let good (x : E 3) := ∃ D : ℝ, 0 ≤ D ∧ ∀ (K : ℝ), 0 ≤ K → ∀ f : E 3 → ℝ,
    (∀ x ∈ G, ∀ y ∈ G, dist x y < δ → |f x-f y| ≤ K) → |f x-f x₀| ≤ D*K
  have hbase : good x₀ := ⟨0,le_rfl,fun K _ f _ => by simp⟩
  have near {x y : E 3} (hx : x ∈ G) (hy : y ∈ G) (hxy : dist y x < δ) (hg : good x) : good y := by
    obtain ⟨D,hD,H⟩ := hg
    refine ⟨D+1,by linarith,fun K hK f h => ?_⟩
    calc |f y-f x₀| ≤ |f y-f x|+|f x-f x₀| := abs_sub_le ..
         _ ≤ K+D*K := add_le_add (h y hy x hx hxy) (H K hK f h)
         _ = (D+1)*K := by ring
  let S := {x | x ∈ G ∧ good x}
  let T := {x | x ∈ G ∧ ¬good x}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr (fun x (h : x ∈ G ∧ good x) =>
    mem_of_superset ((geo.isOpen.inter (isOpen_ball (x := x) (ε := δ))).mem_nhds ⟨h.1,mem_ball_self hδ⟩)
      (fun y hy => ⟨hy.1,near h.1 hy.1 hy.2 h.2⟩))
  have hT : IsOpen T := isOpen_iff_mem_nhds.mpr (fun x (h : x ∈ G ∧ ¬good x) =>
    mem_of_superset ((geo.isOpen.inter (isOpen_ball (x := x) (ε := δ))).mem_nhds ⟨h.1,mem_ball_self hδ⟩)
      (fun y hy => ⟨hy.1,fun hg => h.2 (near hy.1 h.1 (dist_comm x y ▸ hy.2) hg)⟩))
  have hcover : G ⊆ S ∪ T := fun x hx => (em (good x)).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)
  have hdis : Disjoint S T := disjoint_left.mpr (fun _ a b => b.2 a.2)
  have allgood (x : G) : good x := by
    rcases geo.connected.isPreconnected.subset_or_subset hS hT hdis hcover with h|h
    · exact (h x.property).2
    · exact ((h hx₀).2 hbase).elim
  choose D hD H using allgood
  let U (i : G) := ball (i:E 3) δ
  have cover : closure G ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨s,hs⟩ := geo.bounded.isCompact_closure.elim_finite_subcover U (fun _ => isOpen_ball) cover
  refine ⟨1+∑ i ∈ s, D i,add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => hD i)),?_⟩
  intro K hK f hf x hx
  obtain ⟨i,his,hxi⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
  have hh := Finset.single_le_sum (s := s) (f := D) (fun j _ => hD j) his
  calc |f x-f x₀| ≤ |f x-f i|+|f i-f x₀| := abs_sub_le ..
       _ ≤ K+D i*K := add_le_add (hf x hx i i.property hxi) (H i K hK f hf)
       _ ≤ (1+∑ j ∈ s, D j)*K := by rw [add_mul,one_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right hh hK) _

/-- A bounded spatial derivative on a connected smooth conductor controls the
oscillation from any fixed conductor point. The constant depends on the geometry. -/
theorem conductor_oscillation_from_derivative {G : Set (E 3)} (geo : Geometry G)
    {x₀ : E 3} (hx₀ : x₀ ∈ G) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℝ), 0 ≤ k → ∀ f : E 3 → ℝ,
      (∀ x ∈ G, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ k) →
      ∀ x ∈ G, |f x-f x₀| ≤ D*k := by
  obtain ⟨δ,C,hδ,hC,H⟩ := geometry_short_segments geo
  obtain ⟨D,hD,step⟩ := conductor_oscillation_from_local geo hx₀ hδ
  refine ⟨D*(C*δ),by positivity,?_⟩
  intro k hk f h x hx
  have line {y p : E 3} (hs : segment ℝ y p ⊆ G) : |f y-f p| ≤ k*dist y p := by
    have z := (convex_segment (𝕜 := ℝ) y p).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h z (hs hz)).1) (fun z hz => (h z (hs hz)).2) (right_mem_segment ℝ y p) (left_mem_segment ℝ y p)
    simpa only [Real.norm_eq_abs,dist_eq_norm] using z
  have adj (y) (hy : y ∈ G) (z) (hz : z ∈ G) (hd : dist y z < δ) : |f y-f z| ≤ k*(C*δ) := by
    obtain ⟨p,hyp,hzp,hp⟩ := H y hy z hz hd
    calc |f y-f z| ≤ |f y-f p|+|f p-f z| := abs_sub_le ..
         _ ≤ k*dist y p+k*dist z p := add_le_add (line hyp) ((abs_sub_comm (f p) (f z)) ▸ line hzp)
         _ = k*(dist y p+dist z p) := (mul_add ..).symm
         _ ≤ k*(C*δ) := mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hd.le hC)) hk
  exact (step _ (by positivity) f adj x hx).trans_eq (by ring)

/-- Pulling a scalar back to physical space bounds its gradient by the
lifted gradient times the fixed norm of the physical inclusion. -/
theorem physical_scalar_derivative_bound {u : E 5 → ℝ} {x : E 3}
    (hu : DifferentiableAt ℝ u (liftPhysical x)) :
    ‖fderiv ℝ (fun y => u (liftPhysical y)) x‖ ≤ ‖gradient u (liftPhysical x)‖*‖physicalLiftLinear‖ := by
  have hd : DifferentiableAt ℝ u (physicalLiftLinear x) := (physicalLiftLinear_apply x) ▸ hu
  have eq := (hd.hasFDerivAt.comp x physicalLiftLinear.hasFDerivAt).fderiv
  simp only [Function.comp_def,physicalLiftLinear_apply] at eq
  rw [eq,←cartesian_gradient_dual]
  exact ((InnerProductSpace.toDual ℝ (E 5) (gradient u (liftPhysical x))).opNorm_comp_le _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

/-- Subtracting the angular velocity at an interior point gives a
uniformly bounded angular velocity using only its spatial derivative. -/
theorem PhysicalData.angular_oscillation (d : PhysicalData) (geo : Geometry d.conductor)
    {x₀ : E 3} (hx₀ : x₀ ∈ d.conductor) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t k : ℝ}, 0 ≤ k →
      (∀ y ∈ d.conductor5, DifferentiableAt ℝ (d.omega t) y ∧ ‖gradient (d.omega t) y‖ ≤ k) →
      ∀ x ∈ d.conductor, |d.omega t (liftPhysical x)-d.omega t (liftPhysical x₀)| ≤ D*k := by
  obtain ⟨D,hD,H⟩ := conductor_oscillation_from_derivative geo hx₀
  refine ⟨D*‖physicalLiftLinear‖,by positivity,?_⟩
  intro t k hk h x hx
  apply (H (k*‖physicalLiftLinear‖) (by positivity) (fun x => d.omega t (liftPhysical x)) ?_ x hx).trans_eq (by ring)
  intro y hy
  obtain ⟨hs,hb⟩ := h _ ((d.mem_lift_conductor geo _).mpr hy)
  exact ⟨differentiableAt_physical_slice hs,(physical_scalar_derivative_bound hs).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

end Cowling
