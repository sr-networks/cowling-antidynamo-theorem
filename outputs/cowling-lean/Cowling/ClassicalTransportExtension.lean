module

public import Cowling.ClassicalPoloidalForcingBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Agreement in an open conductor preserves all prescribed coordinate
bounds on its closure when both representatives are twice differentiable
with continuous derivatives. -/
theorem SpatialC2BoundOn.congr_conductor {n : ℕ} {G : Set (E n)} (ho : IsOpen G) {f g : E n → ℝ} {k : ℝ}
    (h : SpatialC2BoundOn f (closure G) k) (hg : ContDiff ℝ 2 g) (he : EqOn g f G) :
    SpatialC2BoundOn g (closure G) k := by
  refine ⟨hg,closure_minimal ?_ (coordinate_bound_closed hg k)⟩
  intro x hx
  exact CoordinateC2BoundAt.congr_near (h.2 x (subset_closure hx)) (he.eventuallyEq_of_mem (ho.mem_nhds hx))

/-- The coefficient extension changes the two independent scalar
components used to reconstruct the lifted meridional velocity. -/
def PhysicalData.extendTransport (d : PhysicalData) (T : (E 5 → ℝ) → E 5 → ℝ) : PhysicalData :=
  {d with a := fun t => T (d.a t), vz := fun t => T (d.vz t)}

theorem PhysicalData.lifted_velocity_radial_component (d : PhysicalData) (t : ℝ) (i : Fin 4) :
    (fun y => d.liftedVelocity t y i.castSucc) = fun y => d.a t y*y i.castSucc := by
  fin_cases i <;> rfl

theorem PhysicalData.lifted_velocity_c2 (d : PhysicalData) (t : ℝ) (ha : ContDiff ℝ 2 (d.a t)) (hz : ContDiff ℝ 2 (d.vz t)) :
    ContDiff ℝ 2 (d.liftedVelocity t) := by
  apply (contDiff_piLp 2).2
  apply Fin.lastCases
  · exact hz
  · intro i
    rw [d.lifted_velocity_radial_component]
    exact ha.mul (EuclideanSpace.proj i.castSucc : E 5 →L[ℝ] ℝ).contDiff

/-- Uniformly extended coefficients preserve the physical poloidal
equation and its wall regularity. On the whole closed conductor the
replacement velocity has exactly the same value, including its normal
component on each wall. -/
theorem PhysicalData.extend_transport_spec (d : PhysicalData) (geo : Geometry d.conductor)
    {T : (E 5 → ℝ) → E 5 → ℝ} {C η₀ η₁ k : ℝ}
    (hT : ∀ {f : E 5 → ℝ}, SpatialC2BoundOn f (closure d.conductor5) k →
      EqOn (T f) f (closure d.conductor5) ∧ SpatialC2BoundOn (T f) univ (C*k))
    (hc : UniformSpatialBounds d η₀ η₁ k) :
    let b := d.extendTransport T
    UniformSpatialBounds b η₀ η₁ k ∧ (d.PoloidalEquation → b.PoloidalEquation) ∧
      (∀ {t}, 0 < t → d.PoloidalWallSmoothness t → b.PoloidalWallSmoothness t) ∧
      ∀ t, 0 ≤ t → EqOn (b.liftedVelocity t) (d.liftedVelocity t) (closure d.conductor5) ∧
        SpatialC2BoundOn (b.a t) univ (C*k) ∧ SpatialC2BoundOn (b.vz t) univ (C*k) := by
  intro b
  have ho := (d.lifted_conductor_open_bounded geo).1
  have A (t : ℝ) (ht : 0 ≤ t) := hT (hc.a_c2 t ht)
  have Z (t : ℝ) (ht : 0 ≤ t) := hT (show SpatialC2BoundOn (d.vz t) (closure d.conductor5) k from hc.velocity_c2 t ht 4)
  have vel (t : ℝ) (ht : 0 ≤ t) : EqOn (b.liftedVelocity t) (d.liftedVelocity t) (closure d.conductor5) := by
    intro x hx
    change !₂[T (d.a t) x*x 0,T (d.a t) x*x 1,T (d.a t) x*x 2,T (d.a t) x*x 3,T (d.vz t) x] = _
    rw [(A t ht).1 hx,(Z t ht).1 hx]
    rfl
  have vs (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ 2 (b.liftedVelocity t) := b.lifted_velocity_c2 t (A t ht).2.1 (Z t ht).2.1
  refine ⟨⟨hc.eta0_pos,hc.bound_nonneg,hc.ellipticity,hc.eta_c2,?_,?_,hc.eta_axis_quotient,hc.omega_gradient⟩,?_,?_,?_⟩
  · intro t ht
    exact (hc.a_c2 t ht).congr_conductor ho (A t ht).2.1 ((A t ht).1.mono subset_closure)
  · intro t ht i
    exact (hc.velocity_c2 t ht i).congr_conductor ho ((contDiff_piLp 2).1 (vs t ht) i)
      (fun x hx => congrArg (fun v : E 5 => v i) (vel t ht (subset_closure hx)))
  · intro he t ht x hx
    change deriv (fun s => d.wInterior s x) t = d.eta t x*laplacian (d.wInterior t) x -
      dot (b.liftedVelocity t x) (gradient (d.wInterior t) x) - 2*T (d.a t) x*d.wInterior t x
    rw [vel t ht.le (subset_closure hx),(A t ht.le).1 (subset_closure hx)]
    exact he t ht x hx
  · intro t ht hs
    exact ⟨hs.interior,hs.exterior,hs.diffusivity,fun _ => ((A t ht.le).2.1.of_le (by decide : (1:ℕ∞ω) ≤ 2)).contDiffAt,
      fun _ => ((vs t ht.le).of_le (by decide : (1:ℕ∞ω) ≤ 2)).contDiffAt⟩
  · intro t ht
    exact ⟨vel t ht,(A t ht).2,(Z t ht).2⟩

/-- All five coordinate functions have a common twice-differentiable
bound on any given compact subset of the lift. -/
theorem compact_lifted_coordinate_bounds {K : Set (E 5)} (hK : IsCompact K) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ i : Fin 5, ∀ x ∈ K, CoordinateC2BoundAt (fun y : E 5 => y i) x N := by
  choose M hM hm using fun i : Fin 5 => compact_coordinate_jet_bound hK (show ContDiff ℝ 2 (fun y : E 5 => y i) from
    (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).contDiff)
  have h (i : Fin 5) : M i ≤ ∑ j, M j := Finset.single_le_sum (fun j _ => zero_le_one.trans (hM j)) (Finset.mem_univ i)
  exact ⟨∑ j, M j,(hM 0).trans (h 0),fun i x hx => (hm i x hx).mono (h i)⟩

/-- The cutoff transport coefficients control both volume sources on a
fixed compact set. Their constant uses only the scalar coefficient bound,
the cutoff, and the coordinate size on that set. -/
theorem PhysicalData.cutoff_poloidal_forcing_bound (b : PhysicalData) {t : ℝ} {k : ℝ} (hk : 0 ≤ k)
    (ha : SpatialC2BoundOn (b.a t) univ k) (hz : SpatialC2BoundOn (b.vz t) univ k)
    {β : E 5 → ℝ} (hβ : ContDiff ℝ 2 β) {x : E 5} {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hcut : CoordinateC2BoundAt β x M) (hcoord : ∀ i : Fin 5, CoordinateC2BoundAt (fun y : E 5 => y i) x N) (w : E 5 → ℝ) :
    |poloidalLaplacianForcing (fun y => β y • b.liftedVelocity t y) (fun y => β y*b.a t y) w x| ≤
      21*(4*M*(4*k*N))*poloidalPotentialJet w x := by
  let L := 4*k*N
  have hL : k ≤ L := by dsimp [L]; nlinarith only [mul_nonneg hk (sub_nonneg.mpr hN),hk]
  have v (i : Fin 5) : CoordinateC2BoundAt (fun y => b.liftedVelocity t y i) x L := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (show CoordinateC2BoundAt (b.vz t) x k from hz.2 x trivial).mono hL
    · rw [b.lifted_velocity_radial_component]
      exact coordinate_bound_product ha.1 (EuclideanSpace.proj j.castSucc : E 5 →L[ℝ] ℝ).contDiff (ha.2 x trivial) (hcoord j.castSucc)
  have hv := b.lifted_velocity_c2 t ha.1 hz.1
  have V (j : Fin 5) : CoordinateC2BoundAt (fun y => (β y • b.liftedVelocity t y) j) x (4*M*L) :=
    coordinate_bound_product hβ ((contDiff_piLp 2).1 hv j) hcut (v j)
  have a : CoordinateC2BoundAt (fun y => β y*b.a t y) x (4*M*L) :=
    coordinate_bound_product hβ ha.1 hcut ((show CoordinateC2BoundAt (b.a t) x k from ha.2 x trivial).mono hL)
  exact (by norm_num : (6+3*(5:ℝ)) = 21) ▸ poloidal_forcing_pointwise (w := w)
    (mul_nonneg (by linarith only [hM] : 0 ≤ 4*M) (hk.trans hL)) V a

end Cowling
