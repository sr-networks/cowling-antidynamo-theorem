module

public import Cowling.WeakToroidalInterpolation
public import Cowling.WeakMeridionalFlowDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

theorem meridional_speed_le (c : Coefficients) (r : ℝ) (x : E 3) :
    ‖(withoutAngularVelocity c).velocity r x‖ ≤ ‖c.velocity r x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm3_sq,withoutAngularVelocity,Coefficients.velocity]
  nlinarith only [sq_nonneg (c.omega (r,x)*x 0),sq_nonneg (c.omega (r,x)*x 1)]

/-- Ampère's law pairs the poloidal energy with the actual toroidal current.
The other factor is exactly the conductor norm of the recovered potential. -/
theorem poloidal_energy_current_bound {G : Set (E 3)} (geo : Geometry G) {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) (u : poloidalEnergySpace)
    (hu : cylindricalCurl u = meridionalProjection b) :
    ‖meridionalProjection b‖^2 ≤ ‖azimuthalProjection j‖*‖poloidalRestriction geo u.val‖ := by
  have h := energy_poloidal_ampere geo (axisymmetric_component_graphs hg ha).2 (axisymmetric_meridional_projection ha) u
  rw [hu,real_inner_self_eq_norm_sq,←poloidalRestriction_lift] at h
  exact h.trans_le ((real_inner_le_norm ..).trans_eq (by rw [LinearIsometry.norm_map]))

/-- For arbitrary admissible flow the two energy inequalities follow from
Faraday's equation, global Ampère recovery and interpolation. The forcing
quantities are the conductor poloidal potential and the unsigned toroidal
mass over the conductor and all vacuum cavities. -/
theorem solution_component_damping {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Coefficients}, Admissible G c a M L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ T ≥ (0:ℝ),
      let Eₘ := fun r => ‖meridionalProjection (B r)‖^2/2
      let Eₐ := fun r => ‖azimuthalProjection (B r)‖^2/2
      ∀ᵐ r ∂volume.restrict (Icc 0 T),
        (∀ u : poloidalEnergySpace, cylindricalCurl u = meridionalProjection (B r) →
          deriv Eₘ r+Eₘ r ≤ C*‖poloidalRestriction geo u.val‖^2) ∧
        ∀ W : ToroidalTestWeight G, (∀ᵐ x ∂angularMeasure, 1 ≤ W.value x) →
          deriv Eₐ r+Eₐ r ≤ C*(‖meridionalProjection (B r)‖^2+
            (∫ x, W.value x*|physicalCirculation (B r) x| ∂angularMeasure)^2) := by
  obtain ⟨V,_,hpower⟩ := solution_component_power_bounds geo ha hM hL
  obtain ⟨U,hU,hvel⟩ := uniform_velocity_bound (η₀ := a) (η₁ := M) geo.isOpen.measurableSet geo.bounded hL
  let A := (U^2+V^2)/a
  let H := A+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 < H := by dsimp [H]; linarith only [hA]
  let ε := a/(2*H)
  have he : 0 < ε := by dsimp [ε]; positivity
  have heq : H*ε = a/2 := by dsimp [ε]; field_simp
  obtain ⟨K,hK,hi⟩ := geometry_toroidal_interpolation geo he
  let C := max (H^2/(2*a)) (max A (H*K))
  have hC : H^2/(2*a) ≤ C := le_max_left ..
  have hCA : A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCK : H*K ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hA.trans hCA,?_⟩
  intro c hc B J sol hsym T hT
  obtain ⟨⟨_,hpm⟩,⟨_,hpt⟩⟩ := solution_component_energy_derivatives geo ha hM hL hc sol hsym hT
  have hμ := Measure.restrict_mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ h => h.1) (le_refl volume)
  filter_upwards [hpm,hpt,ae_mono hμ sol.graph,ae_mono hμ (hpower hc sol hsym),ae_mono hμ (hvel c hc),
    ae_restrict_mem measurableSet_Icc] with r hp ht hg hw hv hr
  have hs := solution_preserves_initial_symmetry geo ha hM hL hc sol hsym hr.1
  obtain ⟨h₁,h₂⟩ := hw U hU (hv.mono (fun x h => (meridional_speed_le c r x).trans h))
  let m := ‖meridionalProjection (B r)‖
  let b := ‖azimuthalProjection (B r)‖
  let k := ‖azimuthalProjection (J r)‖
  let l := ‖meridionalProjection (J r)‖
  have hy (v x y : ℝ) : v*x*y ≤ v^2/a*x^2+a/4*y^2 := by
    field_simp; nlinarith only [sq_nonneg (2*v*x-a*y)]
  have hU' : U^2/a ≤ A := div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) ha.le
  have hV' : V^2/a ≤ A := div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) ha.le
  rw [hp,ht]; constructor
  · intro u hu
    let q := ‖poloidalRestriction geo u.val‖
    have hm : m^2 ≤ k*q := poloidal_energy_current_bound geo hg hs u hu
    have habs : H*k*q ≤ a/2*k^2+H^2/(2*a)*q^2 := by field_simp; nlinarith only [sq_nonneg (a*k-H*q)]
    change _ ≤ U*m*k-a*k^2 at h₁
    change _+m^2/2 ≤ C*q^2
    have hh := mul_le_mul_of_nonneg_left hm hH.le
    dsimp [H] at hh habs hC
    nlinarith only [h₁,hy U m k,mul_le_mul_of_nonneg_right hU' (sq_nonneg m),hh,habs,
      mul_le_mul_of_nonneg_right hC (sq_nonneg q),mul_nonneg ha.le (sq_nonneg k),sq_nonneg m]
  · intro W hW
    let N := ∫ x, W.value x*|physicalCirculation (B r) x| ∂angularMeasure
    have hint : b^2 ≤ ε*l^2+K*N^2 := hi hg hs W hW
    have hh := mul_le_mul_of_nonneg_left hint hH.le
    rw [mul_add,←mul_assoc,heq] at hh
    dsimp [H] at hh
    change _ ≤ (U*b+V*m)*l-a*l^2 at h₂
    change _+b^2/2 ≤ C*(m^2+N^2)
    dsimp [H] at hCK
    nlinarith only [h₂,hy U b l,hy V m l,hh,mul_le_mul_of_nonneg_right hCK (sq_nonneg N),
      mul_le_mul_of_nonneg_right hU' (sq_nonneg b),mul_le_mul_of_nonneg_right hV' (sq_nonneg m),
      mul_le_mul_of_nonneg_right hCA (sq_nonneg m),sq_nonneg b]

end Cowling.Weak
