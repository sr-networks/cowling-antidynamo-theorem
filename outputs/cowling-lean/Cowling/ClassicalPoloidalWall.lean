module

public import Cowling.ClassicalVacuumFlux

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The normalized gradient of a smooth conductor defining function is the
unit normal directed from the conductor into the vacuum. -/
def definingUnitNormal {n : ℕ} (f : E n → ℝ) (x : E n) : E n :=
  ‖gradient f x‖⁻¹ • gradient f x

theorem defining_normal_enters_vacuum {n : ℕ} {G U : Set (E n)} {f : E n → ℝ}
    (hU : IsOpen U) {x : E n} (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hz : f x = 0)
    (hd : fderiv ℝ f x ≠ 0) (hside : ∀ y ∈ U, y ∈ G ↔ f y < 0) :
    ‖definingUnitNormal f x‖ = 1 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), x+s • definingUnitNormal f x ∈ (closure G)ᶜ := by
  let g := gradient f x
  let ν := definingUnitNormal f x
  have hg : g ≠ 0 := by
    intro hn
    apply hd
    rw [←cartesian_gradient_dual]
    change (InnerProductSpace.toDual ℝ (E n)) g = 0
    rw [hn,map_zero]
  have hnorm := norm_pos_iff.mpr hg
  have hn : ‖ν‖ = 1 := by
    change ‖‖g‖⁻¹ • g‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),inv_mul_cancel₀ hnorm.ne']
  have hdν : fderiv ℝ f x ν = ‖g‖ := by
    calc fderiv ℝ f x ν = ‖g‖⁻¹ * inner ℝ g g := by
           rw [←cartesian_gradient_dual]
           change ((InnerProductSpace.toDual ℝ (E n)) g) (‖g‖⁻¹ • g) = _
           rw [map_smul,smul_eq_mul]
           rfl
         _ = _ := by rw [real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hnorm.ne']
  let L (s : ℝ) := x+s • ν
  have hL : HasDerivAt L ν 0 := by
    simpa only [L,Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const ν)
  have hL₀ : L 0 = x := by simp [L]
  have hdf : HasDerivAt (f ∘ L) ‖g‖ 0 := by
    rw [←hdν]
    exact (hf.differentiableOn (by simp) x hx |>.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL₀.symm
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hdf.hasDerivWithinAt (s := Ioi 0))
  obtain ⟨W,hW,hxW,_,hpos⟩ := regular_wall_positive_side hU hf hside hx hd
  have hnear : ∀ᶠ r in 𝓝[>] (0:ℝ), L r ∈ W :=
    (hL.continuousAt.eventually (hL₀.symm ▸ hW.mem_nhds hxW)).filter_mono nhdsWithin_le_nhds
  refine ⟨hn,?_⟩
  filter_upwards [hs.eventually (Ioi_mem_nhds hnorm),hnear,self_mem_nhdsWithin] with r hr hw hrpos
  apply (hpos (L r) hw).mpr
  change 0 < slope (f ∘ L) 0 r at hr
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,hL₀,hz,sub_zero,sub_zero] at hr
  exact (div_pos_iff_of_pos_right (show 0 < r from hrpos)).mp hr

/-- A smooth conductor supplies a normal at every boundary point directly
from its regular defining chart. -/
def smoothWallNormal {n : ℕ} {G : Set (E n)} (hs : SmoothBoundary G) (x : ↥(frontier G)) : E n :=
  let f := Classical.choose (Classical.choose_spec (hs x x.property)).2.2
  definingUnitNormal f x

theorem smooth_wall_normal_ray {n : ℕ} {G : Set (E n)} (hs : SmoothBoundary G) (x : ↥(frontier G)) :
    ‖smoothWallNormal hs x‖ = 1 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), (x : E n)+r • smoothWallNormal hs x ∈ (closure G)ᶜ := by
  let H := Classical.choose_spec (hs x x.property)
  let f := Classical.choose H.2.2
  have h := Classical.choose_spec H.2.2
  exact defining_normal_enters_vacuum H.1 H.2.1 h.1 h.2.1 h.2.2.1 h.2.2.2

theorem smooth_vacuum_frontier {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hs : SmoothBoundary G) :
    frontier (closure G)ᶜ = frontier G := by
  rw [isClosed_closure.isOpen_compl.frontier_eq,smooth_boundary_vacuum_closure ho hs,ho.frontier_eq]
  ext x
  simp only [Set.mem_sdiff,mem_compl_iff,not_not]
  exact and_comm

/-- For the actual lifted current z and diffusivity η, the three harmonic
Dirichlet extensions satisfy the weighted normal-flux inequality at every
conductor wall. The physical geometry fixes the orientation at every point. -/
theorem PhysicalData.poloidal_weighted_boundary_flux (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ K : ℝ} (hc : UniformSpatialBounds d η₀ η₁ K) {t : ℝ} (ht : 0 ≤ t)
    {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ) {uη uz uΦ : E 5 → ℝ}
    (hE : VacuumHarmonicExtension (closure d.conductor5)ᶜ (d.eta t) uη)
    (hZ : VacuumHarmonicExtension (closure d.conductor5)ᶜ (fun y => d.eta t y*laplacian (d.wInterior t) y) uz)
    (hP : VacuumHarmonicExtension (closure d.conductor5)ᶜ (fun y => d.eta t y*Φ (laplacian (d.wInterior t) y)) uΦ)
    (x : ↥(frontier d.conductor5)) {m sη sz sΦ : ℝ} (hm : HasDerivAt Φ m (laplacian (d.wInterior t) x))
    (dη : HasVacuumNormalTrace uη x (smoothWallNormal geo.liftedBoundary x) sη)
    (dz : HasVacuumNormalTrace uz x (smoothWallNormal geo.liftedBoundary x) sz)
    (dΦ : HasVacuumNormalTrace uΦ x (smoothWallNormal geo.liftedBoundary x) sΦ) :
    m*sz ≤ sΦ+(laplacian (d.wInterior t) x*m-Φ (laplacian (d.wInterior t) x))*sη := by
  have hfront := smooth_vacuum_frontier (d.lifted_conductor_open_bounded geo).1 geo.liftedBoundary
  exact vacuum_weighted_convex_flux isClosed_closure.isOpen_compl
    (fun y hy => hc.eta0_pos.le.trans (hc.ellipticity t ht y (frontier_subset_closure (hfront ▸ hy))).1)
    hΦ hE hZ hP (hfront.symm ▸ x.property) (smooth_wall_normal_ray geo.liftedBoundary x).2 hm dη dz dΦ

end Cowling
