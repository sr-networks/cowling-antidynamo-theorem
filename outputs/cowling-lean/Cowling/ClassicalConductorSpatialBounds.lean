module

public import Cowling.ClassicalAxisymmetricExtension
public import Cowling.ClassicalComponentTheorem
public import Cowling.ClassicalCoefficientBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The coefficient norm bounds the values and the first and second Cartesian
partials on the closed conductor. Smoothness is required only near each point
of the closed conductor at the time in question. -/
structure ConductorSpatialBounds (d : PhysicalData) (η₀ η₁ k : ℝ) : Prop where
  eta0_pos : 0 < η₀
  bound_nonneg : 0 ≤ k
  ellipticity : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, η₀ ≤ d.eta t x ∧ d.eta t x ≤ η₁
  eta_c2 : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.eta t) x ∧ CoordinateC2BoundAt (d.eta t) x k
  a_c2 : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.a t) x ∧ CoordinateC2BoundAt (d.a t) x k
  velocity_c2 : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, ∀ i : Fin 5,
    ContDiffAt ℝ 2 (fun y => d.liftedVelocity t y i) x ∧ CoordinateC2BoundAt (fun y => d.liftedVelocity t y i) x k
  eta_axis_quotient : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, |d.etaRadialQuotient t x| ≤ k
  omega_gradient : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, ‖gradient (d.omega t) x‖ ≤ k

/-- Each spatial representative is smooth and axisymmetric at every relevant time
and agrees locally with its physical coefficient on the whole closed conductor. -/
structure SpatialCoefficientRepresentative (K : Set (E 5)) (f : ℝ → E 5 → ℝ) where
  value : ℝ → E 5 → ℝ
  regular : ∀ t ≥ (0:ℝ), ContDiff ℝ 2 (value t)
  symmetric : ∀ t ≥ (0:ℝ), Axisymmetric5 (value t)
  agrees : ∀ t ≥ (0:ℝ), ∀ x ∈ K, value t =ᶠ[𝓝 x] f t

theorem PhysicalData.spatial_coefficient_representative (d : PhysicalData) (geo : Geometry d.conductor) {f : ℝ → E 5 → ℝ}
    (axis : ∀ t ≥ (0:ℝ), Axisymmetric5 (f t)) (reg : ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (f t) x) :
    Nonempty (SpatialCoefficientRepresentative (closure d.conductor5) f) := by
  have H (t : ℝ) : ∃ F : E 5 → ℝ, 0 ≤ t → ContDiff ℝ 2 F ∧ Axisymmetric5 F ∧ ∀ x ∈ closure d.conductor5, F =ᶠ[𝓝 x] f t := by
    by_cases ht : 0 ≤ t
    · obtain ⟨F,hF⟩ := d.axisymmetric_coefficient_representative geo (axis t ht) (reg t ht)
      exact ⟨F,fun _ => hF⟩
    · exact ⟨0,fun hp => (ht hp).elim⟩
  choose F hF using H
  exact ⟨F,fun t ht => (hF t ht).1,fun t ht => (hF t ht).2.1,fun t ht => (hF t ht).2.2⟩

/-- The three physical scalar coefficients determine diffusivity and all
components of the lifted meridional velocity. -/
structure SpatialCoefficientExtension (d : PhysicalData) where
  eta : SpatialCoefficientRepresentative (closure d.conductor5) d.eta
  a : SpatialCoefficientRepresentative (closure d.conductor5) d.a
  vz : SpatialCoefficientRepresentative (closure d.conductor5) d.vz

def SpatialCoefficientExtension.data {d : PhysicalData} (E : SpatialCoefficientExtension d) : PhysicalData :=
  {d with eta := E.eta.value, a := E.a.value, vz := E.vz.value}

theorem ConductorSpatialBounds.extension {d : PhysicalData} {η₀ η₁ k : ℝ} (h : ConductorSpatialBounds d η₀ η₁ k)
    (geo : Geometry d.conductor) (axis : d.AxisymmetricData) : Nonempty (SpatialCoefficientExtension d) := by
  have H := fun t ht => (axis t ht).2.2.2.2
  obtain ⟨e⟩ := d.spatial_coefficient_representative geo (fun t ht => (H t ht).1) (fun t ht x hx => (h.eta_c2 t ht x hx).1)
  obtain ⟨a⟩ := d.spatial_coefficient_representative geo (fun t ht => (H t ht).2.1) (fun t ht x hx => (h.a_c2 t ht x hx).1)
  obtain ⟨v⟩ := d.spatial_coefficient_representative (f := d.vz) geo (fun t ht => (H t ht).2.2.1) (fun t ht x hx => (h.velocity_c2 t ht x hx 4).1)
  exact ⟨e,a,v⟩

theorem SpatialCoefficientExtension.velocity_near {d : PhysicalData} (S : SpatialCoefficientExtension d)
    {t : ℝ} (ht : 0 ≤ t) {x : E 5} (hx : x ∈ closure d.conductor5) :
    S.data.liftedVelocity t =ᶠ[𝓝 x] d.liftedVelocity t := by
  filter_upwards [S.a.agrees t ht x hx,S.vz.agrees t ht x hx] with y ha hz
  change !₂[S.a.value t y*y 0,S.a.value t y*y 1,S.a.value t y*y 2,S.a.value t y*y 3,S.vz.value t y] = _
  rw [ha,hz]
  rfl

theorem SpatialCoefficientExtension.quotient_eq {d : PhysicalData} (S : SpatialCoefficientExtension d)
    {t : ℝ} (ht : 0 ≤ t) {x : E 5} (hx : x ∈ closure d.conductor5) :
    S.data.etaRadialQuotient t x = d.etaRadialQuotient t x := by
  have H := S.eta.agrees t ht x hx
  have J (i : Fin 5) := (cartesian_partial_congr_near H i).eq_of_nhds
  have JJ := (cartesian_partial_congr_near (cartesian_partial_congr_near H 0) 0).eq_of_nhds
  simp only [PhysicalData.etaRadialQuotient,SpatialCoefficientExtension.data,radialEuler,J,JJ]

theorem SpatialCoefficientExtension.uniform_bounds {d : PhysicalData} (S : SpatialCoefficientExtension d) {η₀ η₁ k : ℝ}
    (h : ConductorSpatialBounds d η₀ η₁ k) : UniformSpatialBounds S.data η₀ η₁ k := by
  refine ⟨h.eta0_pos,h.bound_nonneg,?_,?_,?_,?_,?_,h.omega_gradient⟩
  · intro t ht x hx
    change η₀ ≤ S.eta.value t x ∧ S.eta.value t x ≤ η₁
    rw [(S.eta.agrees t ht x hx).eq_of_nhds]
    exact h.ellipticity t ht x hx
  · intro t ht
    exact ⟨S.eta.regular t ht,fun x hx => (h.eta_c2 t ht x hx).2.congr_near (S.eta.agrees t ht x hx)⟩
  · intro t ht
    exact ⟨S.a.regular t ht,fun x hx => (h.a_c2 t ht x hx).2.congr_near (S.a.agrees t ht x hx)⟩
  · intro t ht i
    have hv := S.data.lifted_velocity_c2 t (S.a.regular t ht) (S.vz.regular t ht)
    exact ⟨(contDiff_piLp 2 |>.1 hv) i,fun x hx => (h.velocity_c2 t ht x hx i).2.congr_near
      ((S.velocity_near ht hx).mono (fun _ he => congrArg (fun y : E 5 => y i) he))⟩
  · intro t ht x hx
    rw [S.quotient_eq ht hx]
    exact h.eta_axis_quotient t ht x hx

end Cowling
