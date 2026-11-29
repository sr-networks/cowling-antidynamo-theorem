module

public import Cowling.ClassicalCavityNodeGradient
public import Cowling.ClassicalParabolicCavityGradient
public import Cowling.ClassicalToroidalParabolicData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These four scalar bounds concern the actual physical data over one time
window. The two boundary quantities are the cavity circulations and their
signed rotational forcing. -/
structure PhysicalData.ToroidalWindowBounds (d : PhysicalData) (c : CavityFamily) (a P : ℝ)
    (shearFlux : ℝ → Fin c.count → ℝ := fun t j => c.boundaryFlux j (d.sourceFlux t)) : Prop where
  scalar : ∀ t ∈ Icc a (a+1), ∀ x ∈ closure d.conductor5, |d.qInterior t x| ≤ P
  source : ∀ t ∈ Icc a (a+1), ∀ x ∈ d.conductor5, |d.forcing5 t x| ≤ P
  amplitude : ∀ t ∈ Icc a (a+1), ∀ j, |c.amplitude j t| ≤ P
  shear : ∀ t ∈ Icc a (a+1), ∀ j, |shearFlux t j| ≤ P

theorem cartesian_gradient_const_mul {n : ℕ} {f : E n → ℝ} {x : E n} (h : DifferentiableAt ℝ f x) (c : ℝ) :
    gradient (fun y => c*f y) x = c • gradient f x := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  rw [map_smul,cartesian_gradient_dual,cartesian_gradient_dual,fderiv_const_mul h]

/-- Time cutoff and the smooth lifts of the physical cavity values give a
wall-gradient estimate with a small coefficient on the circulation rates.
A two-point comparison estimates the interior gradient on the same window. -/
theorem PhysicalCavitySections.toroidal_wall_and_bulk_feedback {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K N : ℝ, 0 < K ∧ 0 < N ∧ ∀ {a U X : ℝ}, 0 < a → 0 ≤ U → 0 ≤ X → d.ToroidalWindowBounds c a U g →
      (∀ t ∈ Ioc a (a+1), ∀ j, |deriv (fun s => (s-a)*c.amplitude j s) t| ≤ X) →
      (∀ t ∈ Icc a (a+1), ∀ y ∈ frontier d.conductor5, ‖(t-a) • gradient (d.qInterior t) y‖ ≤ K*U+ε*X) ∧
      ∀ t ∈ Ioc a (a+1), ∀ x ∈ d.conductor5, ‖(t-a) • gradient (d.qInterior t) x‖ ≤ N*(U+X) := by
  obtain ⟨ψ,smooth,trace⟩ := P.smooth_toroidal_wall_lifts vac htr hm
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  have hk := hc.bound_nonneg
  obtain ⟨D,hD,lip⟩ := d.sqrt_diffusivity_lipschitz geo hc
  obtain ⟨K,J,hK,hJ,est⟩ := parabolic_wall_and_bulk_gradient_with_modes ho hb geo.liftedBoundary smooth hc.eta0_pos (abs_nonneg η₁)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hk) hD hε
  let L := 2+9*k
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  refine ⟨K*L,J*L,mul_pos hK (zero_lt_one.trans_le hL),mul_pos hJ (zero_lt_one.trans_le hL),?_⟩
  intro a U X ha hU hX data rate
  let χ := fun t : ℝ => t-a
  let r := fun t y => χ t*d.qInterior t y
  let node := fun t j => χ t*c.amplitude j t
  let I := Icc a (a+1)
  have ht₀ (t) (ht : t ∈ I) := ha.trans_le ht.1
  have chi (t) (ht : t ∈ I) : |χ t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith only [ht.2]
  have hU' : U ≤ L*U := le_mul_of_one_le_left hU hL
  have rcont : ContinuousOn (fun q : ℝ × E 5 => r q.1 q.2) (I ×ˢ closure d.conductor5) :=
    (continuous_fst.continuousOn.sub continuousOn_const).mul (fun q hq =>
      (reg.joint q.1 (ht₀ q.1 hq.1) q.2 hq.2).continuousAt.continuousWithinAt)
  have rtime (t) (ht : t ∈ I) (x) (hx : x ∈ closure d.conductor5) :
      HasDerivAt (fun s => r s x) (d.qInterior t x+χ t*deriv (fun s => d.qInterior s x) t) t := by
    have qt := (time_slice_jet ((reg.joint t (ht₀ t ht) x hx).differentiableAt (by decide))).differentiableAt.hasDerivAt
    simpa only [r,χ,Pi.mul_def,one_mul] using ((hasDerivAt_id' t).sub_const a).mul qt
  have rs (t) (ht : t ∈ I) (x) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 (r t) x :=
    contDiffAt_const.mul (reg.spatial t (ht₀ t ht) x hx)
  have rg (t) (ht : t ∈ I) (x) (hx : x ∈ closure d.conductor5) : gradient (r t) x = χ t • gradient (d.qInterior t) x :=
    cartesian_gradient_const_mul ((reg.spatial t (ht₀ t ht) x hx).differentiableAt (by decide)) _
  have scaled (t) (ht : t ∈ I) {b : ℝ} (h : |b| ≤ U) : |χ t*b| ≤ L*U :=
    (abs_mul ..).le.trans ((mul_le_mul (chi t ht) h (abs_nonneg _) zero_le_one).trans ((one_mul U).le.trans hU'))
  have pde (t) (ht' : t ∈ Ioc a (a+1)) (x) (hx : x ∈ d.conductor5) := d.toroidal_nondivergence_data hc reg eq
    (ht₀ t (Ioc_subset_Icc_self ht')) hx
  have est' := est (r := r) (d := node) (η := d.eta) (v := d.toroidalParabolicDrift) (hU.trans hU') hX rcont
    (fun t ht x hx => ⟨(rtime t (Ioc_subset_Icc_self ht) x (subset_closure hx)).differentiableAt,
      rs t (Ioc_subset_Icc_self ht) x (subset_closure hx)⟩) (fun t ht x hx => by
        have h := pde t ht x hx
        refine ⟨h.1,h.2.1,?_⟩
        have hI := Ioc_subset_Icc_self ht
        have hz := subset_closure hx
        have qr := reg.spatial t (ht₀ t hI) x hz
        rw [(rtime t hI x hz).deriv,show laplacian (r t) x = _ from cartesian_laplacian_const_mul qr (χ t),rg t hI x hz,real_inner_smul_right]
        have ident : d.qInterior t x+χ t*deriv (fun s => d.qInterior s x) t-d.eta t x*(χ t*laplacian (d.qInterior t) x)-
            χ t*inner ℝ (d.toroidalParabolicDrift t x) (gradient (d.qInterior t) x) =
            d.qInterior t x+χ t*(d.forcing5 t x-d.toroidalReaction t x*d.qInterior t x) := by linear_combination χ t*h.2.2.2
        rw [ident]
        have reaction : |d.toroidalReaction t x*d.qInterior t x| ≤ 9*k*U := by
          rw [abs_mul]
          exact mul_le_mul h.2.2.1 (data.scalar t hI x hz) (abs_nonneg _) (by positivity)
        have force := (abs_sub ..).trans (add_le_add (data.source t hI x hx) reaction)
        have cut := (abs_mul (χ t) _).le.trans (mul_le_mul (chi t hI) force (abs_nonneg _) zero_le_one)
        exact (abs_add_le ..).trans ((add_le_add (data.scalar t hI x hz) cut).trans_eq (by dsimp only [L]; ring)))
    (fun t ht x hx => scaled t ht (data.scalar t ht x hx)) (fun x _ => by simp [r,χ])
    (fun t ht y hy => by
      have h := (trace t (ht₀ t ht).le).2 hy
      change (∑ j, c.amplitude j t*ψ j y) = d.qInterior t y at h
      change χ t*d.qInterior t y = ∑ j, (χ t*c.amplitude j t)*ψ j y
      rw [←h,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => (mul_assoc ..).symm))
    (fun j => by
      have cn (t) (ht : t ∈ I) : ContDiffAt ℝ 1 (fun t => node t j) t :=
        (contDiffAt_id.sub contDiffAt_const).mul (P.amplitude_time_c1 vac htr hm reg j (ht₀ t ht))
      exact ⟨by simp [node,χ],fun t ht => (cn t ht).continuousAt.continuousWithinAt,
        fun t ht => (cn t (Ioc_subset_Icc_self ht)).differentiableAt (by decide)⟩)
    (fun t ht j => scaled t ht (data.amplitude t ht j)) rate
  constructor
  · intro t ht y hy
    have h := est'.1 t ht y hy ((rs t ht y (frontier_subset_closure hy)).of_le (by decide))
    rw [rg t ht y (frontier_subset_closure hy)] at h
    exact h.trans_eq (by ring)
  · intro t ht x hx
    have h := est'.2 (fun t ht x hx y hy => lip t (ht₀ t (Ioc_subset_Icc_self ht)).le x (subset_closure hx) y (subset_closure hy)) t ht x hx
    rw [rg t (Ioc_subset_Icc_self ht) x (subset_closure hx)] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX hL) hJ.le])

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_wall_and_bulk_feedback {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K N : ℝ, 0 < K ∧ 0 < N ∧ ∀ {a U X : ℝ}, 0 < a → 0 ≤ U → 0 ≤ X → d.ToroidalWindowBounds c a U →
      (∀ t ∈ Ioc a (a+1), ∀ j, |deriv (fun s => (s-a)*c.amplitude j s) t| ≤ X) →
      (∀ t ∈ Icc a (a+1), ∀ y ∈ frontier d.conductor5, ‖(t-a) • gradient (d.qInterior t) y‖ ≤ K*U+ε*X) ∧
      ∀ t ∈ Ioc a (a+1), ∀ x ∈ d.conductor5, ‖(t-a) • gradient (d.qInterior t) x‖ ≤ N*(U+X) :=
  P.sections.toroidal_wall_and_bulk_feedback (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac htr hm hc reg eq hε

/-- Cutting off the physical solution by elapsed time gives zero initial
data. Lifting the actual wall values and applying the collar estimate
bounds the toroidal wall gradient with any prescribed positive coefficient
in front of the cutoff circulation derivatives. -/
theorem PhysicalCavitySections.toroidal_wall_feedback {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a U X : ℝ}, 0 < a → 0 ≤ U → 0 ≤ X → d.ToroidalWindowBounds c a U g →
      (∀ t ∈ Ioc a (a+1), ∀ j, |deriv (fun s => (s-a)*c.amplitude j s) t| ≤ X) →
      ∀ t ∈ Icc a (a+1), ∀ y ∈ frontier d.conductor5, ‖(t-a) • gradient (d.qInterior t) y‖ ≤ K*U+ε*X := by
  obtain ⟨K,N,hK,_,est⟩ := P.toroidal_wall_and_bulk_feedback g vac htr hm hc reg eq hε
  refine ⟨K,hK,?_⟩
  intro a U X ha hU hX data rate
  exact (est ha hU hX data rate).1

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_wall_feedback {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a U X : ℝ}, 0 < a → 0 ≤ U → 0 ≤ X → d.ToroidalWindowBounds c a U →
      (∀ t ∈ Ioc a (a+1), ∀ j, |deriv (fun s => (s-a)*c.amplitude j s) t| ≤ X) →
      ∀ t ∈ Icc a (a+1), ∀ y ∈ frontier d.conductor5, ‖(t-a) • gradient (d.qInterior t) y‖ ≤ K*U+ε*X :=
  P.sections.toroidal_wall_feedback (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac htr hm hc reg eq hε

end Cowling
