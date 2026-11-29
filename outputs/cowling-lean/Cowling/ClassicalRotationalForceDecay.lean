module

public import Cowling.ClassicalPoloidalFieldDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The lifted rotation source uses only a value and radius-weighted
derivatives of the poloidal potential and the gradient of angular velocity. -/
theorem lifted_rotational_source_bound {u angular : E 5 → ℝ} {x : E 5} {m k : ℝ}
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hv : |u x| ≤ m)
    (hd : ∀ i : Fin 5, (1+‖x‖)*|spatialPartial i u x| ≤ m) (hw : ‖gradient angular x‖ ≤ k) :
    |-spatialPartial 4 u x * radialEuler angular x+(2*u x+radialEuler u x)*spatialPartial 4 angular x| ≤ 10*m*k := by
  have om (i : Fin 5) : |spatialPartial i angular x| ≤ k :=
    (show |spatialPartial i angular x| ≤ ‖gradient angular x‖ from PiLp.norm_apply_le (gradient angular x) i).trans hw
  have uj (i : Fin 4) : |x i.castSucc*spatialPartial i.castSucc u x| ≤ m := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x i.castSucc).trans (le_add_of_nonneg_left zero_le_one))
      (abs_nonneg _)).trans (hd i.castSucc)
  have ru : |radialEuler u x| ≤ 4*m := by
    calc _ ≤ ∑ i : Fin 4, |x i.castSucc*spatialPartial i.castSucc u x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _i : Fin 4, m := Finset.sum_le_sum (fun i _ => uj i)
         _ = _ := by simp
  have rw₀ : |radialEuler angular x| ≤ 4*(‖x‖*k) := by
    calc _ ≤ ∑ i : Fin 4, |x i.castSucc*spatialPartial i.castSucc angular x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _i : Fin 4, ‖x‖*k := Finset.sum_le_sum (fun i _ => by
           rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le x i.castSucc) (om _) (abs_nonneg _) (norm_nonneg _))
         _ = _ := by simp
  have uz : ‖x‖*|spatialPartial 4 u x| ≤ m :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans (hd 4)
  have first : |-spatialPartial 4 u x * radialEuler angular x| ≤ 4*m*k := by
    rw [abs_mul,abs_neg]
    calc _ ≤ |spatialPartial 4 u x| * (4*(‖x‖*k)) := mul_le_mul_of_nonneg_left rw₀ (abs_nonneg _)
         _ = 4*(‖x‖*|spatialPartial 4 u x|)*k := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uz (by norm_num)) hk
  have sum : |2*u x+radialEuler u x| ≤ 6*m := by
    have hu : |2*u x| ≤ 2*m := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hv (by norm_num)
    exact ((abs_add_le ..).trans (add_le_add hu ru)).trans_eq (by ring)
  have second : |(2*u x+radialEuler u x)*spatialPartial 4 angular x| ≤ 6*m*k := by
    rw [abs_mul]
    exact mul_le_mul sum (om 4) (abs_nonneg _) (mul_nonneg (by norm_num) hm)
  exact ((abs_add_le ..).trans (add_le_add first second)).trans_eq (by ring)

/-- Angular shear times the already bounded poloidal field controls the
physical source in the toroidal equation throughout the closed conductor. -/
theorem PhysicalData.toroidal_forcing_from_weighted_potential (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (htr : d.TransmissionRegularity)
    (hm : d.InteriorExtensionsAgree) (hw : ∀ t ≥ (2:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.wInterior t) x)
    (pot : ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ t ≥ (2:ℝ), ∀ x : E 5,
      |d.w t x| ≤ C*Real.exp (-σ*t) ∧
        ∀ i : Fin 5, (1+‖x‖)*|spatialPartial i (d.w t) x| ≤ C*Real.exp (-σ*t)) :
    UniformExpBoundFrom d.forcing5 (closure d.conductor5) 2 := by
  obtain ⟨C,σ,hC,hσ,bound⟩ := pot
  have hG := d.lifted_conductor_open_bounded geo
  refine ⟨10*C*k,σ,mul_nonneg (mul_nonneg (by norm_num) hC) hc.bound_nonneg,hσ,?_⟩
  intro t ht x hx
  have hp : 0 < t := by linarith
  have eq := open_side_first_jet hG.1 hx (hw t ht x hx) (htr t hp.le).1.contDiffAt
    (mem_of_superset self_mem_nhdsWithin (fun y hy => (hm t hp.le y (subset_closure hy)).1))
  have hu := bound t ht x
  have dh (i : Fin 5) : spatialPartial i (d.wInterior t) x = spatialPartial i (d.w t) x := by
    unfold spatialPartial; rw [eq.2]
  have force := lifted_rotational_source_bound (mul_nonneg hC (Real.exp_pos _).le) hc.bound_nonneg ((congrArg abs eq.1).le.trans hu.1)
    (fun i => (dh i).symm ▸ hu.2 i) (hc.omega_gradient t hp.le x hx)
  exact force.trans_eq (by ring)

/-- The differential-rotation source in the toroidal equation decays
uniformly to and including the conductor wall. It requires only the stated
gradient bound on angular velocity. -/
theorem PhysicalData.toroidal_forcing_decay_of_poloidal_current (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (htr : d.TransmissionRegularity)
    (hm : d.InteriorExtensionsAgree) (hi : d.InteriorClassicalRegularity) (hv : d.VacuumHarmonicity)
    (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    UniformExpBoundFrom d.forcing5 (closure d.conductor5) 2 := by
  exact d.toroidal_forcing_from_weighted_potential geo hc htr hm
    (fun t ht x hx => ((hr t (by linarith)).spatial x hx).of_le (by decide))
    (d.poloidal_weighted_derivatives_decay geo htr hm hi hv hr hz)

end Cowling
