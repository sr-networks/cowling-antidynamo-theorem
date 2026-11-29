module

public import Cowling.ClassicalVariationalTransport
public import Cowling.ClassicalCurrentPowerForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The current flux left after harmonic extension is controlled in dual
wall norms by the second-order jet of the actual poloidal potential. The
transport lift and its support use a fixed extension of the conductor coefficients. -/
theorem PhysicalData.variational_wall_forcing_jet (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ K : Set (E 5), ∃ C : ℝ, IsCompact K ∧ 0 < C ∧ ∀ {p q η₀ η₁ k : ℝ}, 2 ≤ p → p.HolderConjugate q →
      UniformSpatialBounds d η₀ η₁ k → d.InteriorExtensionsAgree → d.TransmissionRegularity → d.PoloidalEquation →
      d.VacuumHarmonicity → ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
      (∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)) →
      Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      ∀ {X : VacuumCoreExhaustion d.conductor5} {f v J}, X.Extension f v J →
      EqOn f (fun x => d.eta t x*laplacian (d.wInterior t) x) (frontier d.conductor5) → ∀ g : VacuumEnergyTest ⊤,
      let z := laplacian (d.wInterior t)
      let c (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x)
      |(∫ x, g x*(d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 J f g| ≤
        C*k*(∫ x, |g x|^q ∂(A.measure : Measure (E 5)))^(1/q)*(∫ x in K ∩ (closure d.conductor5)ᶜ, poloidalPotentialJet (d.w t) x^p)^(1/p) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have hn : d.conductor5.Nonempty := ⟨liftPhysical x,(d.mem_lift_conductor geo x).mpr hx⟩
  obtain ⟨T,_,B,_,hB,extend⟩ := smooth_conductor_uniform_c2_extension ho geo.liftedBoundary hb
  let b := d.extendTransport T
  obtain ⟨R,hR,rad⟩ := hb.closure.exists_pos_norm_le
  let β : ContDiffBump (0 : E 5) := ⟨R+1,R+2,by linarith,by linarith⟩
  let K := tsupport (β : E 5 → ℝ)
  have hK : IsCompact K := β.hasCompactSupport
  have one (y : ↥(frontier d.conductor5)) : (β : E 5 → ℝ) =ᶠ[𝓝 (y:E 5)] fun _ => 1 := by
    have hy : (y:E 5) ∈ ball 0 (R+1) := by rw [mem_ball,dist_zero_right]; linarith only [rad y (frontier_subset_closure y.property)]
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx using β.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hβ : ContDiff ℝ 2 (β : E 5 → ℝ) := β.contDiff
  obtain ⟨Q,hQ,poisson⟩ := A.core_poisson_pair_bound ho hb hn hK
  obtain ⟨M,hM,hm⟩ := compact_coordinate_jet_bound hK hβ
  obtain ⟨N,hN,coord⟩ := compact_lifted_coordinate_bounds hK
  let D := (closure d.conductor5)ᶜ
  let V := 21*(4*M*(4*B*N))
  have vp : 0 < V := by
    have mp := zero_lt_one.trans_le hM
    have bp := zero_lt_one.trans_le hB
    have np := zero_lt_one.trans_le hN
    dsimp [V]; positivity
  refine ⟨K,Q*V,hK,mul_pos (zero_lt_one.trans_le hQ) vp,?_⟩
  intro p q η₀ η₁ k hp hpq hc hm₀ htr he hv t ht hs hr far X f v J h data g z c
  obtain ⟨hc',he',hs',ht'⟩ := d.extend_transport_spec geo (T := T) (C := B)
    (fun h => ⟨(extend hc.bound_nonneg h).1,(extend hc.bound_nonneg h).2.2⟩) hc
  obtain ⟨vel,ha,hz⟩ := ht' t ht.le
  have hV : ContDiff ℝ 2 (b.liftedVelocity t) := (contDiff_piLp 2).2 (fun i => (hc'.velocity_c2 t ht.le i).1)
  obtain ⟨U,ureg,uk,us,matchU,lap⟩ := b.compact_vacuum_transport geo htr hv ht (hs' ht hs) hr hV
    (hc'.a_c2 t ht.le).1 hβ hK one
  let F : VacuumEnergyTest ⊤ := ⟨U,ureg.of_le (by decide),uk,subset_univ _⟩
  obtain ⟨a,L,kF⟩ := X.extension_exists F
  have decomp := b.current_wall_poisson_decomposition geo A hm₀ htr (he' he) hv ht (hs' ht hs) hr far h kF data ureg matchU g
  have err := poisson kF ureg (fun x _ hx => cartesian_laplacian_zero_off (fun hs => hx (us hs))) hp hpq g
  let Cb (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (b.liftedVelocity t x)
  have same : (∫ x, g x*(d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x) ∂(A.measure : Measure (E 5))) =
      ∫ x, g x*(d.eta t x*fderiv ℝ z x (A.normal x)+Cb x*z x) ∂(A.measure : Measure (E 5)) := by
    apply integral_congr_ae (A.carried.mono _)
    intro x hx
    dsimp only [c,Cb]
    rw [vel (frontier_subset_closure hx)]
  have bound (x : E 5) (hx : x ∈ K ∩ D) : |laplacian F x| ≤ (V*k)*poloidalPotentialJet (d.w t) x := by
    change |laplacian U x| ≤ _
    rw [lap x hx.2,abs_neg]
    have estimate := b.cutoff_poloidal_forcing_bound (mul_nonneg (zero_le_one.trans hB) hc.bound_nonneg) ha hz hβ hM hN
      (hm x hx.1) (fun i => coord i x hx.1) (d.w t)
    have coef : 21*(4*M*(4*(B*k)*N)) = V*k := by dsimp only [V]; ring
    exact coef ▸ estimate
  have hp₀ : 0 < p := by linarith only [hp]
  have jet := d.vacuum_jet_integrable geo htr ht hs hr hK hp₀.le
  have norm := power_norm_le_of_pointwise (hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet) hp₀
    (mul_nonneg vp.le hc.bound_nonneg) (poloidal_potential_jet_nonneg (d.w t)) jet bound
  change (∫ x, g x*(d.eta t x*fderiv ℝ z x (A.normal x)+Cb x*z x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 J f g = _ at decomp
  rw [same,decomp]
  exact err.trans ((mul_le_mul_of_nonneg_left norm (mul_nonneg (zero_le_one.trans hQ)
    (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))).trans_eq (by ring))

end Cowling
