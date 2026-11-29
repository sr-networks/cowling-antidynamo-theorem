module

public import Cowling.ClassicalCurrent
public import Cowling.ClassicalExterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A uniform bound on the spatial slope of the time derivative controls the
change of a spatial slope between two times. The proof uses finite differences
in space and does not differentiate a spatial derivative in time. -/
theorem spatial_slope_time_increment {f : ℝ → ℝ → ℝ} {s t M : ℝ} (hs : s ≤ t) (hM : 0 ≤ M)
    (time : ∀ r ∈ Icc s t, ∀ z ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ (fun u => f u z) r)
    (space : ∀ r ∈ Icc s t, ∀ z ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ (fun y => deriv (fun u => f u y) r) z ∧
      ‖deriv (fun y => deriv (fun u => f u y) r) z‖ ≤ M) :
    ‖deriv (fun y => f t y - f s y) 0‖ ≤ M*(t-s) := by
  have h₀ : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  apply norm_deriv_le_of_lip' (mul_nonneg hM (sub_nonneg.mpr hs))
  filter_upwards [isOpen_Ioo.mem_nhds h₀] with y hy
  let g (r : ℝ) := f r y - f r 0
  have gd (r : ℝ) (hr : r ∈ Icc s t) : HasDerivAt g (deriv (fun u => f u y) r-deriv (fun u => f u 0) r) r :=
    ((time r hr y hy).hasDerivAt).sub ((time r hr 0 h₀).hasDerivAt)
  have H := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le (f := g) (C := M*‖y-0‖)
    (fun r hr => (gd r hr).differentiableAt) (fun r hr => by
      rw [(gd r hr).deriv]
      exact (convex_Ioo (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun z hz => (space r hr z hz).1)
        (fun z hz => (space r hr z hz).2) h₀ hy) (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  have eq : (f t y-f s y)-(f t 0-f s 0) = g t-g s := by dsimp only [g]; ring
  change ‖(f t y-f s y)-(f t 0-f s 0)‖ ≤ _
  rw [eq]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs),mul_right_comm] using H

/-- A physical coordinate line selects the corresponding lifted spatial derivative. -/
theorem lifted_line_derivative {u : E 5 → ℝ} (x : E 3) (i : Fin 3) (z : ℝ)
    (h : DifferentiableAt ℝ u (liftPhysical (x+z • EuclideanSpace.single i 1))) :
    HasDerivAt (fun a : ℝ => u (liftPhysical (x+a • EuclideanSpace.single i 1)))
      (spatialPartial (physicalDirection i) u (liftPhysical (x+z • EuclideanSpace.single i 1))) z := by
  let v : E 3 := EuclideanSpace.single i 1
  have line : HasDerivAt (fun a : ℝ => x+a • v) v z := by
    simpa only [Pi.add_def,one_smul,zero_add] using (hasDerivAt_const z x).add ((hasDerivAt_id' z).smul_const v)
  have sl := (differentiableAt_physical_slice h).hasFDerivAt.comp_hasDerivAt z line
  exact sl.congr_deriv (physical_slice_partial h i)

/-- The exterior bound for the spatial derivative of the time derivative gives a
uniform bound for the change of each physical spatial derivative of the flux.
Only the existence of the displayed derivatives is used in the far vacuum. -/
theorem exterior_partial_increment {w : ℝ → E 5 → ℝ} {s t R K : ℝ} (hst : s ≤ t) (hK : 0 ≤ K)
    (smooth : Differentiable ℝ (w s) ∧ Differentiable ℝ (w t))
    (time : ∀ r ∈ Icc s t, ∀ y : E 3, R < ‖y‖ → DifferentiableAt ℝ (fun u => w u (liftPhysical y)) r)
    (space : ∀ r ∈ Icc s t, ∀ y : E 3, R < ‖y‖ →
      DifferentiableAt ℝ (fun v => deriv (fun u => w u v) r) (liftPhysical y) ∧
      ‖gradient (fun v => deriv (fun u => w u v) r) (liftPhysical y)‖ ≤ K/(1+‖y‖)^4)
    (x : E 3) (hx : R+1 < ‖x‖) (i : Fin 3) :
    |spatialPartial (physicalDirection i) (w t) (liftPhysical x) -
      spatialPartial (physicalDirection i) (w s) (liftPhysical x)| ≤ 16*K/(1+‖x‖)^4*(t-s) := by
  let v : E 3 := EuclideanSpace.single i 1
  let y (z : ℝ) := x+z • v
  let f (r z : ℝ) := w r (liftPhysical (y z))
  have hv : ‖v‖ = 1 := by simp [v,PiLp.norm_single]
  have size (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) : R < ‖y z‖ ∧ 1+‖x‖ ≤ 2*(1+‖y z‖) := by
    have d : ‖x-y z‖ = |z| := by simp [y,norm_smul,hv]
    have h := norm_le_norm_sub_add x (y z)
    rw [d] at h
    have habs := abs_lt.mpr hz
    constructor <;> linarith only [h,hx,habs,norm_nonneg (y z)]
  have H := spatial_slope_time_increment (f := f) hst (M := 16*K/(1+‖x‖)^4) (by positivity)
    (fun r hr z hz => time r hr (y z) (size z hz).1) (by
      intro r hr z hz
      let u (v : E 5) := deriv (fun t => w t v) r
      obtain ⟨du,bound⟩ := space r hr (y z) (size z hz).1
      have dz := lifted_line_derivative (u := u) x i z du
      refine ⟨dz.differentiableAt,?_⟩
      change ‖deriv (fun a => u (liftPhysical (y a))) z‖ ≤ _
      rw [dz.deriv]
      have coord : |spatialPartial (physicalDirection i) u (liftPhysical (y z))| ≤ ‖gradient u (liftPhysical (y z))‖ :=
        PiLp.norm_apply_le (gradient u (liftPhysical (y z))) (physicalDirection i)
      apply (coord.trans bound).trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have pw := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖) (size z hz).2 4
      rw [mul_pow] at pw
      nlinarith only [mul_le_mul_of_nonneg_left pw hK])
  have eqy : y 0 = x := by simp [y]
  have D (r : ℝ) (hr : Differentiable ℝ (w r)) : HasDerivAt (f r)
      (spatialPartial (physicalDirection i) (w r) (liftPhysical x)) 0 := by
    have z := lifted_line_derivative x i 0 (hr (liftPhysical (y 0)))
    change HasDerivAt (f r) (spatialPartial (physicalDirection i) (w r) (liftPhysical (y 0))) 0 at z
    rwa [eqy] at z
  have slope := ((D t smooth.2).sub (D s smooth.1)).deriv
  change deriv (fun z => f t z-f s z) 0 = _ at slope
  rwa [slope,Real.norm_eq_abs] at H

/-- The three physical derivatives of the flux and its value control the
reconstructed poloidal field, including on the symmetry axis. -/
theorem poloidal_coordinate_falloff {u : E 5 → ℝ} (x : E 3) {K : ℝ} (hK : 0 ≤ K)
    (value : |u (liftPhysical x)| ≤ K/(1+‖x‖)^3) (partials : ∀ i : Fin 3,
      |spatialPartial (physicalDirection i) u (liftPhysical x)| ≤ K/(1+‖x‖)^4) :
    ‖PhysicalData.poloidalFrom u x‖ ≤ 6*K/(1+‖x‖)^3 := by
  let y := liftPhysical x
  have h (i j : Fin 3) : |x i*spatialPartial (physicalDirection j) u y| ≤ ‖x‖*(K/(1+‖x‖)^4) := by
    rw [abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le x i) (partials j) (abs_nonneg _) (norm_nonneg _)
  have hb := physical_norm_le_components (PhysicalData.poloidalFrom u x)
  change ‖PhysicalData.poloidalFrom u x‖ ≤ |-(x 0)*spatialPartial 4 u y|+
    |-(x 1)*spatialPartial 4 u y|+|2*u y+x 0*spatialPartial 0 u y+x 1*spatialPartial 1 u y| at hb
  simp only [neg_mul,abs_neg] at hb
  have hA := abs_add_le (2*u y) (x 0*spatialPartial 0 u y)
  have hB := abs_add_le (2*u y+x 0*spatialPartial 0 u y) (x 1*spatialPartial 1 u y)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hA
  have algebra : 2*(K/(1+‖x‖)^3)+4*‖x‖*(K/(1+‖x‖)^4) ≤ 6*K/(1+‖x‖)^3 := by
    field_simp
    nlinarith only [hK]
  have h₀ : |x 0 * spatialPartial 4 u y| ≤ ‖x‖*(K/(1+‖x‖)^4) := h 0 2
  have h₁ : |x 1 * spatialPartial 4 u y| ≤ ‖x‖*(K/(1+‖x‖)^4) := h 1 2
  have h₂ : |x 0 * spatialPartial 0 u y| ≤ ‖x‖*(K/(1+‖x‖)^4) := h 0 0
  have h₃ : |x 1 * spatialPartial 1 u y| ≤ ‖x‖*(K/(1+‖x‖)^4) := h 1 1
  change |u y| ≤ _ at value
  exact le_trans (by linarith only [hb,hA,hB,value,h₀,h₁,h₂,h₃]) algebra

/-- This is the stated compact-time exterior falloff for the time derivative
of the scalar potential. Differentiability makes the displayed derivatives
ordinary derivatives at the far exterior points where the bounds are used. -/
def PhysicalData.ExteriorTimeFalloff (d : PhysicalData) : Prop :=
  ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
    DifferentiableAt ℝ (fun r => d.w r (liftPhysical x)) t ∧
    DifferentiableAt ℝ (fun y => deriv (fun r => d.w r y) t) (liftPhysical x) ∧
    |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
    ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4

/-- Slicewise physical falloff and the compact-time exterior bounds on the time
derivative give a common integrable magnetic-energy tail on each initial slab. -/
theorem PhysicalData.uniform_poloidal_exterior_bound (d : PhysicalData) (htr : d.TransmissionRegularity)
    (far : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) {T : ℝ} (hT : 0 < T) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) T, ∀ x : E 3, R < ‖x‖ → ‖d.poloidalField s x‖ ≤ C/(1+‖x‖)^3 := by
  obtain ⟨A,R₀,hA,reference⟩ := far T hT
  obtain ⟨K,R,hK,derivatives⟩ := time (T+1) (by linarith)
  let N := A+16*K*T
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨6*N,max R₀ (R+1),by positivity,?_⟩
  intro s hs x hx
  have hr := lt_of_le_of_lt (le_max_right R₀ (R+1)) hx
  have hy := reference x (lt_of_le_of_lt (le_max_left R₀ (R+1)) hx)
  have slab {r : ℝ} (h : r ∈ Icc s T) : r ∈ Ioo (0:ℝ) (T+1) := ⟨hs.1.trans_le h.1,by linarith [h.2]⟩
  have val := (convex_Icc s T).norm_image_sub_le_of_norm_deriv_le (f := fun r => d.w r (liftPhysical x))
    (fun r h => (derivatives r (slab h) x (by linarith)).1) (fun r h => (derivatives r (slab h) x (by linarith)).2.2.1)
    (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)] at val
  apply poloidal_coordinate_falloff x hN
  · have tri := abs_sub_le (d.w s (liftPhysical x)) (d.w T (liftPhysical x)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (d.w s _) (d.w T _)] at tri
    apply (tri.trans (add_le_add val hy.1)).trans
    dsimp only [N]; rw [div_mul_eq_mul_div,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hK hs.1.le,mul_nonneg hK hT.le]
  · intro i
    have v := exterior_partial_increment (w := d.w) hs.2 hK
      ⟨(htr s hs.1.le).1.differentiable (by decide),(htr T hT.le).1.differentiable (by decide)⟩
      (fun r ht y hh => (derivatives r (slab ht) y hh).1)
      (fun r ht y hh => ⟨(derivatives r (slab ht) y hh).2.1,(derivatives r (slab ht) y hh).2.2.2⟩) x hr i
    have coord := (show |spatialPartial (physicalDirection i) (d.w T) (liftPhysical x)| ≤ ‖gradient (d.w T) (liftPhysical x)‖
      from PiLp.norm_apply_le (gradient (d.w T) (liftPhysical x)) (physicalDirection i)).trans hy.2
    let g (r : ℝ) := spatialPartial (physicalDirection i) (d.w r) (liftPhysical x)
    have tri := abs_sub_le (g s) (g T) 0
    rw [sub_zero,sub_zero,abs_sub_comm (g s) (g T)] at tri
    apply (tri.trans (add_le_add v coord)).trans
    dsimp only [N]; rw [div_mul_eq_mul_div,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hK hs.1.le]

end Cowling
