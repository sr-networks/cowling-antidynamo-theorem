module

public import Cowling.ClassicalLiftedVolume
public import Cowling.ClassicalRadialCalculus

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling

theorem cartesian_partial_congr_near {n : ℕ} {f g : E n → ℝ} {x : E n}
    (h : f =ᶠ[𝓝 x] g) (i : Fin n) : spatialPartial i f =ᶠ[𝓝 x] spatialPartial i g :=
  (h.fderiv (𝕜 := ℝ)).mono (fun _ he => congrArg (fun A : E n →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) he)

theorem cartesian_laplacian_congr_near {n : ℕ} {f g : E n → ℝ} {x : E n}
    (h : f =ᶠ[𝓝 x] g) : laplacian f x = laplacian g x :=
  Finset.sum_congr rfl (fun i _ => (cartesian_partial_congr_near (cartesian_partial_congr_near h i) i).eq_of_nhds)

theorem cartesian_partial_regular {n : ℕ} {f : E n → ℝ} {x : E n} {m k : ℕ∞ω}
    (h : ContDiffAt ℝ k f x) (hm : m+1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (spatialPartial i f) x :=
  (h.fderiv_right hm).clm_apply contDiffAt_const

theorem cartesian_partial_sum {n : ℕ} {ι : Type*} [Fintype ι] {f : ι → E n → ℝ}
    {x : E n} (h : ∀ j, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    spatialPartial i (fun y => ∑ j, f j y) x = ∑ j, spatialPartial i (f j) x := by
  simp only [spatialPartial,fderiv_fun_sum (fun j _ => h j),sum_apply]

theorem cartesian_laplacian_sum {n : ℕ} {ι : Type*} [Fintype ι] {f : ι → E n → ℝ}
    {x : E n} (h : ∀ j, ContDiffAt ℝ 2 (f j) x) :
    laplacian (fun y => ∑ j, f j y) x = ∑ j, laplacian (f j) x := by
  have hnear : ∀ᶠ y in 𝓝 x, ∀ j, ContDiffAt ℝ 2 (f j) y :=
    eventually_all.mpr (fun j => (h j).eventually (by decide))
  have he (i : Fin n) : spatialPartial i (fun y => ∑ j, f j y) =ᶠ[𝓝 x] fun y => ∑ j, spatialPartial i (f j) y :=
    hnear.mono (fun _ hy => cartesian_partial_sum (fun j => (hy j).differentiableAt (by decide)) i)
  calc laplacian (fun y => ∑ j, f j y) x = ∑ i, ∑ j, spatialPartial i (spatialPartial i (f j)) x := by
         apply Finset.sum_congr rfl
         intro i _
         rw [(cartesian_partial_congr_near (he i) i).eq_of_nhds]
         exact cartesian_partial_sum (fun j => (cartesian_partial_regular (h j) (m := 1) (by decide) i).differentiableAt_one) i
       _ = _ := Finset.sum_comm

/-- The Cartesian Laplacian of a product contains twice the scalar product of
the gradients. The formula needs only local second spatial regularity. -/
theorem cartesian_laplacian_product {n : ℕ} {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y*g y) x = f x*laplacian g x+g x*laplacian f x+2*dot (gradient f x) (gradient g x) := by
  have he (i : Fin n) : spatialPartial i (fun y => f y*g y) =ᶠ[𝓝 x]
      fun y => f y*spatialPartial i g y+g y*spatialPartial i f y :=
    ((hf.eventually (by decide)).and (hg.eventually (by decide))).mono (fun _ h =>
      cartesian_partial_mul (h.1.differentiableAt (by decide)) (h.2.differentiableAt (by decide)) i)
  have df := hf.differentiableAt (by decide)
  have dg := hg.differentiableAt (by decide)
  have term (i : Fin n) : spatialPartial i (spatialPartial i (fun y => f y*g y)) x =
      f x*spatialPartial i (spatialPartial i g) x+g x*spatialPartial i (spatialPartial i f) x+
        2*(spatialPartial i f x*spatialPartial i g x) := by
    have pf := (cartesian_partial_regular hf (m := 1) (by decide) i).differentiableAt_one
    have pg := (cartesian_partial_regular hg (m := 1) (by decide) i).differentiableAt_one
    rw [(cartesian_partial_congr_near (he i) i).eq_of_nhds]
    have hadd {A B : E n → ℝ} (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
        spatialPartial i (fun y => A y+B y) x = spatialPartial i A x+spatialPartial i B x := by
      simp only [spatialPartial,fderiv_fun_add hA hB,add_apply]
    rw [hadd (A := fun y => f y*spatialPartial i g y) (B := fun y => g y*spatialPartial i f y)
      (df.mul pg) (dg.mul pf),cartesian_partial_mul df pg,cartesian_partial_mul dg pf]
    ring
  simp only [laplacian,term,Finset.sum_add_distrib,←Finset.mul_sum,dot,gradient]

/-- A spatial derivative commutes with the Cartesian Laplacian when the three
spatial derivatives are continuous near the point. -/
theorem cartesian_laplacian_partial {n : ℕ} {f : E n → ℝ} {x : E n}
    (h : ContDiffAt ℝ 3 f x) (j : Fin n) :
    laplacian (spatialPartial j f) x = spatialPartial j (laplacian f) x := by
  have hp (i : Fin n) := cartesian_partial_regular h (m := 2) (by decide) i
  change _ = spatialPartial j (fun y => ∑ i, spatialPartial i (spatialPartial i f) y) x
  rw [cartesian_partial_sum (fun i => (cartesian_partial_regular (hp i) (m := 1) (by decide) i).differentiableAt_one)]
  apply Finset.sum_congr rfl
  intro i _
  have he : spatialPartial i (spatialPartial j f) =ᶠ[𝓝 x] spatialPartial j (spatialPartial i f) :=
    (h.eventually (by decide)).mono (fun _ hz => cartesian_mixed_partials_at (hz.of_le (by decide)) i j)
  exact ((cartesian_partial_congr_near he i).eq_of_nhds).trans (cartesian_mixed_partials_at (hp i) i j)

/-- The time derivative of the lifted Laplacian equals the Laplacian of the
time derivative at every point of joint third-order classical regularity. -/
theorem poloidal_laplacian_time {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : ContDiffAt ℝ 3 W (t,y)) :
    HasDerivAt (fun s => laplacian (fun z => W (s,z)) y)
      (laplacian (fun z => deriv (fun s => W (s,z)) t) y) t := by
  let P (i : Fin n) (p : ℝ × E n) := spatialPartial i (fun z => W (p.1,z)) p.2
  have hP (i : Fin n) : ContDiffAt ℝ 2 (P i) (t,y) := by
    have hjet : P i =ᶠ[𝓝 (t,y)] fun p => fderiv ℝ W p (0,EuclideanSpace.single i 1) :=
      (h.eventually (by decide)).mono (fun p hp => space_slice_jet (hp.differentiableAt (by decide)) i)
    exact ((h.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const).congr_of_eventuallyEq hjet
  have hx : Tendsto (fun z : E n => (t,z)) (𝓝 y) (𝓝 (t,y)) := continuousAt_const.prodMk continuousAt_id
  apply HasDerivAt.fun_sum
  intro i _
  have he : (fun z => deriv (fun s => P i (s,z)) t) =ᶠ[𝓝 y]
      spatialPartial i (fun z => deriv (fun s => W (s,z)) t) :=
    (hx.eventually (h.eventually (by decide))).mono (fun _ hz =>
      ((poloidal_mixed_time_space (hz.of_le (by decide))).2 i).deriv)
  exact ((poloidal_mixed_time_space (hP i)).2 i).congr_deriv (cartesian_partial_congr_near he i).eq_of_nhds

theorem cartesian_laplacian_eq_mathlib {n : ℕ} {f : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 f x) :
    laplacian f x = Laplacian.laplacian f x :=
  (cartesian_laplacian_in_basis h (EuclideanSpace.basisFun (Fin n) ℝ)).trans
    (congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)) x).symm

theorem cartesian_laplacian_sub {n : ℕ} {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y-g y) x = laplacian f x-laplacian g x := by
  rw [cartesian_laplacian_eq_mathlib (hf.sub hg),cartesian_laplacian_eq_mathlib hf,cartesian_laplacian_eq_mathlib hg]
  exact hf.laplacian_sub hg

theorem cartesian_laplacian_const_mul {n : ℕ} {f : E n → ℝ} {x : E n}
    (h : ContDiffAt ℝ 2 f x) (c : ℝ) :
    laplacian (fun y => c*f y) x = c*laplacian f x := by
  rw [cartesian_laplacian_eq_mathlib (contDiffAt_const.mul h),cartesian_laplacian_eq_mathlib h]
  exact InnerProductSpace.laplacian_smul c h

/-- Applying the Laplacian to transport separates transport of the Laplacian
from the first and second spatial derivatives of the velocity coefficients. -/
theorem cartesian_laplacian_transport {n : ℕ} {V : E n → E n} {w : E n → ℝ} {x : E n}
    (hV : ∀ j, ContDiffAt ℝ 2 (fun y => V y j) x) (hw : ContDiffAt ℝ 3 w x) :
    laplacian (fun y => dot (V y) (gradient w y)) x = dot (V x) (gradient (laplacian w) x)+
      (∑ j, spatialPartial j w x*laplacian (fun y => V y j) x)+
      2*∑ j, dot (gradient (fun y => V y j) x) (gradient (spatialPartial j w) x) := by
  have hp (j : Fin n) := cartesian_partial_regular hw (m := 2) (by decide) j
  change laplacian (fun y => ∑ j, V y j*spatialPartial j w y) x =
    (∑ j, V x j*spatialPartial j (laplacian w) x)+_+_
  rw [cartesian_laplacian_sum (f := fun j y => V y j*spatialPartial j w y) (fun j => (hV j).mul (hp j))]
  simp only [cartesian_laplacian_product (hV _) (hp _),cartesian_laplacian_partial hw,Finset.sum_add_distrib,Finset.mul_sum]

/-- The forcing in the poloidal current equation involves the Hessian and
gradient of the potential and spatial derivatives of the velocity and reaction. -/
def poloidalLaplacianForcing {n : ℕ} (V : E n → E n) (a w : E n → ℝ) (x : E n) : ℝ :=
  -2*(∑ j, dot (gradient (fun y => V y j) x) (gradient (spatialPartial j w) x)) -
    (∑ j, spatialPartial j w x*laplacian (fun y => V y j) x)-
    4*dot (gradient a x) (gradient w x)-2*laplacian a x*w x

/-- Differentiating the scalar induction equation twice in space gives the
interior parabolic equation for the actual lifted poloidal current potential.
Every derivative of a coefficient in this identity is spatial. -/
theorem PhysicalData.poloidal_laplacian_equation (d : PhysicalData) (geo : Weak.Geometry d.conductor)
    (hp : d.PoloidalEquation) {t : ℝ} (ht : 0 < t) {x : E 5} (hx : x ∈ d.conductor5)
    (hw : ContDiffAt ℝ 4 (d.wInterior t) x)
    (hjoint : ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,x))
    (hη : ContDiffAt ℝ 2 (d.eta t) x) (ha : ContDiffAt ℝ 2 (d.a t) x)
    (hV : ∀ j, ContDiffAt ℝ 2 (fun y => d.liftedVelocity t y j) x) :
    let w := d.wInterior t
    let z := laplacian w
    deriv (fun s => laplacian (d.wInterior s) x) t - d.eta t x*laplacian z x +
      dot (d.liftedVelocity t x) (gradient z x) - 2*dot (gradient (d.eta t) x) (gradient z x) +
      (2*d.a t x-laplacian (d.eta t) x)*z x = poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) w x := by
  let w := d.wInterior t
  let z := laplacian w
  let V := d.liftedVelocity t
  let η := d.eta t
  let a := d.a t
  let F := fun y => dot (V y) (gradient w y)
  have hs : ContDiffAt ℝ 3 w x := hw.of_le (by decide)
  have hs₂ : ContDiffAt ℝ 2 w x := hw.of_le (by decide)
  have hz : ContDiffAt ℝ 2 z x := ContDiffAt.sum (fun i _ =>
    cartesian_partial_regular (cartesian_partial_regular hw (m := 3) (by decide) i) (m := 2) (by decide) i)
  have hF : ContDiffAt ℝ 2 F x := ContDiffAt.sum (f := fun j y => V y j*spatialPartial j w y)
    (fun j _ => (hV j).mul (cartesian_partial_regular hs (m := 2) (by decide) j))
  have he : (fun y => deriv (fun s => d.wInterior s y) t) =ᶠ[𝓝 x]
      fun y => η y*z y-F y-2*(a y*w y) := by
    filter_upwards [(d.lifted_conductor_open_bounded geo).1.mem_nhds hx] with y hy
    exact (hp t ht y hy).trans (by dsimp only [η,z,F,V,a,w]; ring)
  have hdt := (poloidal_laplacian_time hjoint).deriv.trans (cartesian_laplacian_congr_near he)
  have hprod : ContDiffAt ℝ 2 (fun y => a y*w y) x := ha.mul hs₂
  rw [cartesian_laplacian_sub ((hη.mul hz).sub hF) (contDiffAt_const.mul hprod),
    cartesian_laplacian_sub (hη.mul hz) hF,cartesian_laplacian_const_mul hprod 2,
    cartesian_laplacian_product hη hz,cartesian_laplacian_product ha hs₂,
    show laplacian F x = _ from cartesian_laplacian_transport hV hs] at hdt
  dsimp only
  rw [hdt]
  unfold poloidalLaplacianForcing
  dsimp only [z,η,V,a,w]
  ring

end Cowling
