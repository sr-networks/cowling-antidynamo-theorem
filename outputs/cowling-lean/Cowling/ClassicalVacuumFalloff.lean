module

public import Cowling.ClassicalLiftedVolume
public import Cowling.ClassicalVacuumComparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical far-field estimate gives the limit throughout the
five-dimensional vacuum, since the axisymmetric physical representative
preserves both the radius and the Euclidean norm. -/
theorem axisymmetric_vacuum_limit {D : Set (E 5)} {f : E 5 → ℝ} (rot : Axisymmetric5 f)
    {K R : ℝ} (far : ∀ x : E 3, R < ‖x‖ → |f (liftPhysical x)| ≤ K/(1+‖x‖)^3) :
    Tendsto f (vacuumInfinity D) (𝓝 0) := by
  have large : Tendsto (fun y : E 5 => ‖y‖) (vacuumInfinity D) atTop := tendsto_comap.mono_left inf_le_left
  have bigger : Tendsto (fun y : E 5 => 1+‖y‖) (vacuumInfinity D) atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_left zero_le_one) large
  have decay : Tendsto (fun y : E 5 => K/(1+‖y‖)^3) (vacuumInfinity D) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp bigger)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun y : E 5 => norm_nonneg (f y))) _ decay
  filter_upwards [large.eventually_gt_atTop R] with y hy
  have hr : rhoSquared5 (liftPhysical (physicalSlice y)) = rhoSquared5 y := by
    rw [slice_radius]
    change (rho5 y)^2+0^2 = _
    rw [zero_pow (by decide),add_zero]
    exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have H := far (physicalSlice y) ((physicalSlice_norm y).symm ▸ hy)
  rwa [rot _ y hr rfl,physicalSlice_norm] at H

/-- At a positive time, the ordinary time derivative of an axisymmetric profile is
axisymmetric. The equality is local in time and does not require a time derivative bound. -/
theorem axisymmetric_time_derivative {f : ℝ → E 5 → ℝ} (rot : ∀ t ≥ (0:ℝ), Axisymmetric5 (f t)) {t : ℝ} (ht : 0 < t) :
    Axisymmetric5 (fun y => deriv (fun s => f s y) t) := by
  intro x y hr hz
  exact (show (fun s => f s x) =ᶠ[𝓝 t] fun s => f s y from
    mem_of_superset (Ioi_mem_nhds ht) (fun s hs => rot s hs.le _ _ hr hz)).deriv_eq

end Cowling
