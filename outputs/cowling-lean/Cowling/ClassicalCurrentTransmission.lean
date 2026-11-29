module

public import Cowling.ClassicalWallHessian
public import Cowling.ClassicalNewtonSource

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Equality of two smooth functions on an open side near a contact point
identifies both their values and their differentials at the contact point. -/
theorem open_side_first_jet {n : ℕ} {S : Set (E n)} (ho : IsOpen S) {x : E n} (hx : x ∈ closure S)
    {u v : E n → ℝ} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) (he : u =ᶠ[𝓝[S] x] v) :
    u x = v x ∧ fderiv ℝ u x = fderiv ℝ v x := by
  let : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hd : fderiv ℝ u =ᶠ[𝓝[S] x] fderiv ℝ v := by
    obtain ⟨U,hU,hxU,hEq⟩ := mem_nhdsWithin.mp he
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU),self_mem_nhdsWithin] with y hy hz
    exact (show u =ᶠ[𝓝 y] v from mem_of_superset ((hU.inter ho).mem_nhds ⟨hy,hz⟩) hEq).fderiv_eq
  exact ⟨tendsto_nhds_unique ((hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
    tendsto_nhds_unique (((hu.fderiv_right (m := 0) (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hd)
      ((hv.fderiv_right (m := 0) (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

/-- A smooth exterior representative has the value and full spatial differential
of the physical potential throughout the nearby closed vacuum. -/
theorem PhysicalData.poloidal_vacuum_first_jets (d : PhysicalData) (htx : d.TransmissionRegularity)
    {t : ℝ} (ht : 0 < t) {x : E 5} {W : ℝ × E 5 → ℝ} (he : ContDiffAt ℝ 1 W (t,x))
    (hW : ∀ᶠ p in 𝓝 (t,x), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2) :
    ∀ᶠ p in 𝓝 (t,x), p.2 ∈ closure (closure d.conductor5)ᶜ →
      W p = d.w p.1 p.2 ∧ fderiv ℝ (fun z => W (p.1,z)) p.2 = fderiv ℝ (d.w p.1) p.2 := by
  filter_upwards [he.eventually (by decide),eventually_eventually_nhds.mpr hW,
    (continuous_fst.tendsto (t,x)).eventually (Ioi_mem_nhds ht)] with p hp hpW hpt hc
  have hs : ContDiffAt ℝ 1 (fun z : E 5 => (p.1,z)) p.2 := contDiffAt_const.prodMk contDiffAt_id
  have hp₁ : ContDiffAt ℝ 1 W p := hp
  apply open_side_first_jet isClosed_closure.isOpen_compl hc (hp₁.comp p.2 hs) (htx p.1 hpt.le).1.contDiffAt
  filter_upwards [(hs.continuousAt.tendsto.eventually hpW).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hD using hz hD

/-- Matching through a globally continuously differentiable field gives
equal traces from its two local representatives at every nearby wall
point and time. The representatives can be chosen independently on the two sides. -/
theorem PhysicalData.poloidal_wall_first_jets (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htx : d.TransmissionRegularity) {t : ℝ} (ht : 0 < t)
    (y : ↥(frontier d.conductor5)) {W : ℝ × E 5 → ℝ}
    (hi : ContDiffAt ℝ 1 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,(y:E 5)))
    (he : ContDiffAt ℝ 1 W (t,(y:E 5)))
    (hW : ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2) :
    ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ frontier d.conductor5 →
      d.wInterior p.1 p.2 = W p ∧ fderiv ℝ (d.wInterior p.1) p.2 = fderiv ℝ (fun z => W (p.1,z)) p.2 := by
  have ho := (d.lifted_conductor_open_bounded geo).1
  filter_upwards [hi.eventually (by decide),d.poloidal_vacuum_first_jets htx ht he hW,
    (continuous_fst.tendsto (t,(y:E 5))).eventually (Ioi_mem_nhds ht)] with p hpi hpe hpt hΓ
  have hf : ContDiffAt ℝ 1 (d.w p.1) p.2 := (htx p.1 hpt.le).1.contDiffAt
  have hs : ContDiffAt ℝ 1 (fun z : E 5 => (p.1,z)) p.2 := contDiffAt_const.prodMk contDiffAt_id
  have hpi₁ : ContDiffAt ℝ 1 (fun m : ℝ × E 5 => d.wInterior m.1 m.2) p := hpi
  have hin : ContDiffAt ℝ 1 (d.wInterior p.1) p.2 := hpi₁.comp (f := fun z : E 5 => (p.1,z)) (g := fun m : ℝ × E 5 => d.wInterior m.1 m.2) p.2 hs
  have injet := open_side_first_jet ho (frontier_subset_closure hΓ) hin hf
    (show (fun x => d.wInterior p.1 x) =ᶠ[𝓝[d.conductor5] p.2] d.w p.1 from by
      filter_upwards [self_mem_nhdsWithin] with x hx using (hm p.1 hpt.le x (subset_closure hx)).1)
  have exjet := hpe (frontier_subset_closure ((smooth_vacuum_frontier ho geo.liftedBoundary).symm ▸ hΓ))
  exact ⟨injet.1.trans exjet.1.symm,injet.2.trans exjet.2.symm⟩

/-- Differentiating the two matching traces along time gives matching
values and matching full spatial differentials of the time derivatives. -/
theorem matching_wall_time_derivatives_of_spatial_time {n : ℕ} {u v : ℝ × E n → ℝ} {t : ℝ} {x : E n}
    (hu : SpatialTimeTwoAt u (t,x)) (hv : SpatialTimeTwoAt v (t,x))
    (he : ∀ᶠ s in 𝓝 t, u (s,x) = v (s,x) ∧
      fderiv ℝ (fun y => u (s,y)) x = fderiv ℝ (fun y => v (s,y)) x) :
    let ut (y : E n) := deriv (fun s => u (s,y)) t
    let vt (y : E n) := deriv (fun s => v (s,y)) t
    ut x = vt x ∧ fderiv ℝ ut x = fderiv ℝ vt x := by
  intro ut vt
  refine ⟨(show (fun s => u (s,x)) =ᶠ[𝓝 t] fun s => v (s,x) from he.mono (fun _ h => h.1)).deriv_eq,?_⟩
  suffices H : gradient ut x = gradient vt x by rw [←cartesian_gradient_dual,←cartesian_gradient_dual,H]
  ext i
  have hc : (fun s => spatialPartial i (fun y => u (s,y)) x) =ᶠ[𝓝 t] fun s => spatialPartial i (fun y => v (s,y)) x :=
    he.mono (fun s h => congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h.2)
  exact (hu.time_of_partial i).deriv.symm.trans (hc.deriv_eq.trans (hv.time_of_partial i).deriv)

/-- Full joint smoothness implies the same differentiated wall matching. -/
theorem matching_wall_time_derivatives {n : ℕ} {u v : ℝ × E n → ℝ} {t : ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u (t,x)) (hv : ContDiffAt ℝ 2 v (t,x))
    (he : ∀ᶠ s in 𝓝 t, u (s,x) = v (s,x) ∧
      fderiv ℝ (fun y => u (s,y)) x = fderiv ℝ (fun y => v (s,y)) x) :
    let ut (y : E n) := deriv (fun s => u (s,y)) t
    let vt (y : E n) := deriv (fun s => v (s,y)) t
    ut x = vt x ∧ fderiv ℝ ut x = fderiv ℝ vt x :=
  matching_wall_time_derivatives_of_spatial_time (SpatialTimeTwoAt.of_joint hu) (SpatialTimeTwoAt.of_joint hv) he

/-- This is the advective and zeroth-order part of the lifted induction
operator. The Fréchet form agrees with velocity dotted into the gradient. -/
def poloidalTransport {n : ℕ} (V : E n → E n) (a u : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ u x (V x)+2*a x*u x

theorem poloidal_transport_value {n : ℕ} (V : E n → E n) (a u : E n → ℝ) (x : E n) :
    poloidalTransport V a u x = dot (V x) (gradient u x)+2*a x*u x := by
  rw [poloidalTransport,←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,real_inner_comm,inner_eq_dot]

theorem poloidal_transport_regularity {n : ℕ} {V : E n → E n} {a u : E n → ℝ} {x : E n} {k : ℕ}
    (hV : ContDiffAt ℝ k V x) (ha : ContDiffAt ℝ k a x) (hu : ContDiffAt ℝ (k+1 : ℕ) u x) :
    ContDiffAt ℝ k (poloidalTransport V a u) x :=
  ((hu.fderiv_right (by simp)).clm_apply hV).add ((contDiffAt_const.mul ha).mul (hu.of_le (by simp)))

theorem cartesian_laplacian_c1_at {n : ℕ} {u : E n → ℝ} {x : E n} (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 1 (laplacian u) x := ContDiffAt.sum (fun i _ =>
      cartesian_partial_regular (cartesian_partial_regular hu (m := 2) (by decide) i) (m := 1) (by decide) i)

/-- On each physical wall the exterior value of the time derivative plus
transport equals the interior diffusive current. Their outward derivatives
differ by the normal velocity times the current. Both conclusions follow
from the induction equation, harmonicity and the matching of the potential. -/
theorem PhysicalData.poloidal_current_wall_jump (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htx : d.TransmissionRegularity) (hp : d.PoloidalEquation) (hh : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 < t) (y : ↥(frontier d.conductor5)) {W : ℝ × E 5 → ℝ}
    (hi : SpatialTimeThreeAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,(y:E 5)))
    (he : SpatialTimeThreeAt W (t,(y:E 5)))
    (hW : ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2)
    (hη : ContDiffAt ℝ 1 (d.eta t) y) (ha : ContDiffAt ℝ 1 (d.a t) y) (hV : ContDiffAt ℝ 1 (d.liftedVelocity t) y) :
    let N := smoothWallNormal geo.liftedBoundary y
    let z := laplacian (d.wInterior t)
    let ηz (x : E 5) := d.eta t x*z x
    let L (x : E 5) := deriv (fun s => W (s,x)) t + poloidalTransport (d.liftedVelocity t) (d.a t) (fun v => W (t,v)) x
    ηz y = L y ∧ fderiv ℝ ηz y N-fderiv ℝ L y N = inner ℝ N (d.liftedVelocity t y)*z y := by
  intro N z ηz L
  let w := d.wInterior t
  let v (x : E 5) := W (t,x)
  let ut (x : E 5) := deriv (fun s => d.wInterior s x) t
  let vt (x : E 5) := deriv (fun s => W (s,x)) t
  let P := poloidalTransport (d.liftedVelocity t) (d.a t)
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨ρ⟩ := smooth_wall_global_defining_function ho geo.liftedBoundary hb
  have js := d.poloidal_wall_first_jets geo hm htx ht y hi.point.lower.point.joint he.point.lower.point.joint hW
  have space : ContDiffAt ℝ 3 (fun x : E 5 => (t,x)) y := contDiffAt_const.prodMk contDiffAt_id
  have time : ContinuousAt (fun s : ℝ => (s,(y:E 5))) t := continuousAt_id.prodMk continuousAt_const
  have hsi : ContDiffAt ℝ 3 w y := hi.point.spatial
  have hse : ContDiffAt ℝ 3 v y := he.point.spatial
  have hti : ContDiffAt ℝ 1 ut y := hi.point.lower.point.temporal
  have hte : ContDiffAt ℝ 1 vt y := he.point.lower.point.temporal
  have htjets := matching_wall_time_derivatives_of_spatial_time hi.point.lower he.point.lower
    ((time.tendsto.eventually js).mono (fun s hs => hs y.property))
  have hwall : fderiv ℝ w =ᶠ[𝓝[frontier d.conductor5] (y:E 5)] fderiv ℝ v := by
    filter_upwards [(space.continuousAt.tendsto.eventually js).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hΓ using (hx hΓ).2
  have j₀ := (mem_of_mem_nhds js) y.property
  have hzw := cartesian_laplacian_c1_at hsi
  have hηz : ContDiffAt ℝ 1 ηz y := hη.mul hzw
  have hPi : ContDiffAt ℝ 1 (P w) y := poloidal_transport_regularity hV ha (hsi.of_le (by decide))
  have hPe : ContDiffAt ℝ 1 (P v) y := poloidal_transport_regularity hV ha (hse.of_le (by decide))
  have hj := smooth_wall_transport_jump (hw := geo.liftedBoundary) ρ y (hsi.of_le (by decide)) (hse.of_le (by decide))
    ha.differentiableAt_one hV.differentiableAt_one j₀.1 hwall
  have hzvac : laplacian v y = 0 := by
    let D := (closure d.conductor5)ᶜ
    have hD : IsOpen D := isClosed_closure.isOpen_compl
    have hyD : (y:E 5) ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho geo.liftedBoundary).symm ▸ y.property)
    let : (𝓝[D] (y:E 5)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hyD
    have heq : laplacian v =ᶠ[𝓝[D] (y:E 5)] (fun _ => 0) := by
      have e := space.continuousAt.tendsto.eventually hW
      filter_upwards [(eventually_eventually_nhds.mpr e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hD'
      have hn : v =ᶠ[𝓝 x] d.w t := by filter_upwards [hx,hD.mem_nhds hD'] with z hz hzd using hz hzd
      exact (cartesian_laplacian_congr_near hn).trans (hh t ht.le x hD')
    exact tendsto_nhds_unique (((cartesian_laplacian_c1_at hse).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq) tendsto_const_nhds
  change fderiv ℝ (P w) y N-fderiv ℝ (P v) y N = inner ℝ N (d.liftedVelocity t y)*(z y-laplacian v y) at hj
  rw [hzvac,sub_zero] at hj
  have hdif := open_side_first_jet ho (frontier_subset_closure y.property) hηz (hti.add hPi)
    (show ηz =ᶠ[𝓝[d.conductor5] (y:E 5)] fun x => ut x+P w x from by
      filter_upwards [self_mem_nhdsWithin] with x hx
      change d.eta t x*laplacian w x = deriv (fun s => d.wInterior s x) t+poloidalTransport _ _ w x
      rw [hp t ht x hx,poloidal_transport_value]
      dsimp only [w]; ring)
  have hP : P w y = P v y := by
    change fderiv ℝ w y _+2*_ *w y = fderiv ℝ v y _+2*_ *v y
    rw [hwall.self_of_nhdsWithin y.property,show w y = v y from j₀.1]
  refine ⟨hdif.1.trans (congrArg₂ (·+·) htjets.1 hP),?_⟩
  change fderiv ℝ ηz y N-fderiv ℝ (fun x => vt x+P v x) y N = _
  rw [hdif.2,fderiv_fun_add hti.differentiableAt_one hPi.differentiableAt_one,
    fderiv_fun_add hte.differentiableAt_one hPe.differentiableAt_one,add_apply,add_apply,
    show fderiv ℝ ut y = fderiv ℝ vt y from htjets.2]
  linarith only [hj]

end Cowling
