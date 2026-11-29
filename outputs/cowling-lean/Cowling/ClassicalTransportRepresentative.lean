module

public import Cowling.ClassicalPhysicalBoundaryForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Multiplying both transport coefficients by one scalar multiplies
the entire transport expression by that scalar. -/
theorem poloidal_transport_scale {n : ℕ} (β a w : E n → ℝ) (V : E n → E n) (x : E n) :
    poloidalTransport (fun y => β y • V y) (fun y => β y*a y) w x = β x*poloidalTransport V a w x := by
  simp only [poloidalTransport,map_smul,smul_eq_mul]
  ring

/-- A fixed smooth cutoff equal to one near the wall gives a compact
ambient representative of exterior transport. Its vacuum Laplacian is
exactly the volume forcing with the two cutoff coefficients. -/
theorem PhysicalData.compact_vacuum_transport (d : PhysicalData) (geo : Geometry d.conductor)
    (htx : d.TransmissionRegularity) (hh : d.VacuumHarmonicity) {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t)
    (hr : ∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x))
    (hV : ContDiff ℝ 2 (d.liftedVelocity t)) (ha : ContDiff ℝ 2 (d.a t))
    {β : E 5 → ℝ} (hβ : ContDiff ℝ 2 β) (hk : HasCompactSupport β)
    (hone : ∀ y : ↥(frontier d.conductor5), β =ᶠ[𝓝 (y:E 5)] fun _ => 1) :
    ∃ F : E 5 → ℝ, ContDiff ℝ 2 F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport β ∧
      (∀ y : ↥(frontier d.conductor5), F =ᶠ[𝓝[closure (closure d.conductor5)ᶜ] (y:E 5)] poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)) ∧
      ∀ x ∈ (closure d.conductor5)ᶜ, laplacian F x =
        -poloidalLaplacianForcing (fun y => β y • d.liftedVelocity t y) (fun y => β y*d.a t y) (d.w t) x := by
  let D := (closure d.conductor5)ᶜ
  let V := d.liftedVelocity t
  let a := d.a t
  let w := d.w t
  let P := poloidalTransport V a w
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have ho := (d.lifted_conductor_open_bounded geo).1
  have space (x : E 5) : ContDiffAt ℝ 3 (fun z : E 5 => (t,z)) x := contDiffAt_const.prodMk contDiffAt_id
  have hw (x : E 5) (hx : x ∈ D) : ContDiffAt ℝ 3 w x :=
    (hr x hx).comp (f := fun z : E 5 => (t,z)) (g := fun p : ℝ × E 5 => d.w p.1 p.2) x (space x)
  have hside (x : E 5) (hx : x ∈ tsupport β ∩ closure D) : SmoothSideAt 2 P (closure D) x := by
    by_cases hi : x ∈ D
    · exact ⟨P,poloidal_transport_regularity hV.contDiffAt ha.contDiffAt (hw x hi),EventuallyEq.rfl⟩
    have hΓ : x ∈ frontier d.conductor5 := (smooth_vacuum_frontier ho geo.liftedBoundary) ▸ (hD.frontier_eq.symm ▸ ⟨hx.2,hi⟩)
    obtain ⟨W,hW,heW⟩ := hs.exterior ⟨x,hΓ⟩
    have hloc := d.poloidal_vacuum_first_jets htx ht (hW.of_le (by decide)) heW
    refine ⟨poloidalTransport V a (fun z => W (t,z)),poloidal_transport_regularity hV.contDiffAt ha.contDiffAt (hW.comp x (space x)),?_⟩
    filter_upwards [((space x).continuousAt.tendsto.eventually hloc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hcy
    obtain ⟨hval,hd⟩ := hy hcy
    change fderiv ℝ (fun z => W (t,z)) y (V y)+2*a y*W (t,y) = fderiv ℝ w y (V y)+2*a y*w y
    exact congrArg₂ (·+·) (congrArg (fun L : E 5 →L[ℝ] ℝ => L (V y)) hd) (congrArg (2*a y * ·) hval)
  obtain ⟨B,hB,hBE⟩ := compact_smooth_side_representative (hk.inter_right (isClosed_closure (s := D))) hside
  let F (x : E 5) := β x*B x
  have hrep (x : E 5) (hx : x ∈ closure D) : F =ᶠ[𝓝[closure D] x] fun y => β y*P y := by
    by_cases hK : x ∈ tsupport β
    · exact (hBE x ⟨hK,hx⟩).mono (fun y hy => congrArg (β y * ·) hy)
    · filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hK).filter_mono nhdsWithin_le_nhds] with y hy
      change β y = 0 at hy
      simp only [F,hy,zero_mul]
  refine ⟨F,hβ.mul hB,hk.mul_right,tsupport_mul_subset_left,?_,?_⟩
  · intro y
    have hy : (y:E 5) ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho geo.liftedBoundary).symm ▸ y.property)
    filter_upwards [hrep y hy,(hone y).filter_mono nhdsWithin_le_nhds] with x hx hb
    simpa only [hb,one_mul] using hx
  · intro x hx
    have he := hrep x (subset_closure hx)
    rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (hD.mem_nhds hx) subset_closure)] at he
    have he' : F =ᶠ[𝓝 x] poloidalTransport (fun y => β y • V y) (fun y => β y*a y) w :=
      he.mono (fun y hy => hy.trans (poloidal_transport_scale β a w V y).symm)
    have hcV : ContDiff ℝ 2 (fun y => β y • V y) := hβ.smul hV
    rw [cartesian_laplacian_congr_near he']
    exact poloidal_transport_laplacian_vacuum (fun j => (EuclideanSpace.proj j : E 5 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hcV.contDiffAt)
      (hβ.mul ha).contDiffAt (hw x hx) (mem_of_superset (hD.mem_nhds hx) (fun y hy => hh t ht.le y hy))

/-- The physical boundary forcing has a power-norm estimate by the
explicit vacuum volume forcing. Both the cutoff and the constant depend
only on the fixed geometry, and all wall components enter the norm. -/
theorem PhysicalData.poloidal_wall_forcing_volume_estimate (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ (β : E 5 → ℝ) (C : ℝ), ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      (∀ y : ↥(frontier d.conductor5), β =ᶠ[𝓝 (y:E 5)] fun _ => 1) ∧ 1 ≤ C ∧
      ∀ {p η₀ η₁ k : ℝ}, 2 ≤ p → UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.PoloidalEquation → d.VacuumHarmonicity →
      ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
        (∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)) →
        Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
        ∀ H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x),
        let hG := d.lifted_conductor_open_bounded geo
        let z := laplacian (d.wInterior t)
        let f := poloidalLaplacianForcing (fun y => β y • d.liftedVelocity t y) (fun y => β y*d.a t y) (d.w t)
        (∫ x, |d.eta t x*fderiv ℝ z x (A.normal x) +
          (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x|^p
          ∂(A.measure : Measure (E 5)))^(1/p) ≤ C*(∫ x in tsupport β ∩ (closure d.conductor5)ᶜ, |f x|^p)^(1/p) := by
  obtain ⟨_,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨R,hR,hbound⟩ := hb.closure.exists_pos_norm_le
  let β : ContDiffBump (0 : E 5) := ⟨R+1,R+2,by linarith,by linarith⟩
  have hwall (y : ↥(frontier d.conductor5)) : (β : E 5 → ℝ) =ᶠ[𝓝 (y:E 5)] fun _ => 1 := by
    have hr : (y:E 5) ∈ ball 0 (R+1) := by rw [mem_ball,dist_zero_right]; linarith only [hbound y (frontier_subset_closure y.property)]
    filter_upwards [isOpen_ball.mem_nhds hr] with x hx using β.one_of_mem_closedBall (ball_subset_closedBall hx)
  obtain ⟨C,hC,h⟩ := d.poloidal_wall_forcing_norm_from_harmonic_tests geo A β.hasCompactSupport
  refine ⟨β,C,β.contDiff,β.hasCompactSupport,hwall,hC,?_⟩
  intro p η₀ η₁ k hp hc hm htR heq hv t ht hs hr hfar H hG z f
  have hV : ContDiff ℝ 2 (d.liftedVelocity t) := (contDiff_piLp 2).2 (fun i => (hc.velocity_c2 t ht.le i).1)
  obtain ⟨F,hF,hk,hsub,hmF,hforce⟩ := d.compact_vacuum_transport geo htR hv ht hs hr hV (hc.a_c2 t ht.le).1 β.contDiff β.hasCompactSupport hwall
  have h₁ := h hp hm htR heq hv ht hs hr hfar hF hk (fun x _ hx => cartesian_laplacian_zero_off (fun h => hx (hsub h))) hmF H
  have h₂ : (∫ x in tsupport (β : E 5 → ℝ) ∩ (closure d.conductor5)ᶜ, |laplacian F x|^p) =
      ∫ x in tsupport (β : E 5 → ℝ) ∩ (closure d.conductor5)ᶜ, |f x|^p := by
    apply setIntegral_congr_fun ((isClosed_tsupport _).measurableSet.inter isClosed_closure.isOpen_compl.measurableSet)
    intro x hx
    change |laplacian F x|^p = |f x|^p
    rw [show laplacian F x = -f x from hforce x hx.2,abs_neg]
  exact h₁.trans_eq (congrArg (fun a : ℝ => C*a^(1/p)) h₂)

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_wall_forcing_from_volume (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_wall_forcing_volume_estimate d geo A) :=
  @PhysicalData.poloidal_wall_forcing_volume_estimate d geo A

end Cowling
