module

public import Cowling.Model
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality and physical energy decomposition

The results in this file follow from the actual Cartesian reconstruction formulas.
They do not assume a PDE decay estimate. The integral statements include the
integrability hypotheses required by the real Bochner integral.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Cowling

/-- The Cartesian dot product agrees with the real Euclidean inner product. -/
lemma inner_eq_dot {n : ℕ} (u v : E n) : inner ℝ u v = dot u v := by
  simp [dot, PiLp.inner_apply, mul_comm]

namespace PhysicalData

/-- The reconstructed poloidal and toroidal vectors are orthogonal in Cartesian coordinates. -/
theorem poloidalFrom_dot_toroidalFrom (u v : E 5 → ℝ) (x : E 3) :
    dot (poloidalFrom u x) (toroidalFrom v x) = 0 := by
  simp [dot, Fin.sum_univ_succ, poloidalFrom, toroidalFrom]
  ring

/-- The actual Euclidean inner product of the two reconstructed fields vanishes. -/
theorem poloidalFrom_inner_toroidalFrom (u v : E 5 → ℝ) (x : E 3) :
    inner ℝ (poloidalFrom u x) (toroidalFrom v x) = 0 := by
  rw [inner_eq_dot]
  exact poloidalFrom_dot_toroidalFrom u v x

/-- The physical poloidal and toroidal fields are pointwise orthogonal. -/
theorem poloidalField_inner_toroidalField (d : PhysicalData) (t : ℝ) (x : E 3) :
    inner ℝ (d.poloidalField t x) (d.toroidalField t x) = 0 :=
  poloidalFrom_inner_toroidalFrom (d.w t) (d.q t) x

/-- The squared physical field norm is the sum of the squared component norms. -/
theorem magneticField_norm_sq (d : PhysicalData) (t : ℝ) (x : E 3) :
    ‖d.magneticField t x‖ ^ 2 =
      ‖d.poloidalField t x‖ ^ 2 + ‖d.toroidalField t x‖ ^ 2 := by
  change ‖d.poloidalField t x + d.toroidalField t x‖ ^ 2 = _
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real
    (poloidalField_inner_toroidalField d t x)

/-- The physical field norm is bounded by the sum of its two component norms. -/
theorem magneticField_norm_le (d : PhysicalData) (t : ℝ) (x : E 3) :
    ‖d.magneticField t x‖ ≤ ‖d.poloidalField t x‖ + ‖d.toroidalField t x‖ := by
  exact norm_add_le _ _

/-- `poloidalEnergy3` is the physical-space integral of the squared poloidal norm. -/
def poloidalEnergy3 (d : PhysicalData) (t : ℝ) : ℝ :=
  ∫ x : E 3, ‖d.poloidalField t x‖ ^ 2

/-- `toroidalEnergy3` is the physical-space integral of the squared toroidal norm. -/
def toroidalEnergy3 (d : PhysicalData) (t : ℝ) : ℝ :=
  ∫ x : E 3, ‖d.toroidalField t x‖ ^ 2

/-- Integrable squared component norms give finite physical magnetic energy. -/
theorem hasFiniteMagneticEnergy_of_components (d : PhysicalData) (t : ℝ)
    (hp : Integrable (fun x : E 3 => ‖d.poloidalField t x‖ ^ 2) volume)
    (ha : Integrable (fun x : E 3 => ‖d.toroidalField t x‖ ^ 2) volume) :
    d.HasFiniteMagneticEnergy t := by
  exact (hp.add ha).congr (Filter.Eventually.of_forall
    (fun x => (magneticField_norm_sq d t x).symm))

/-- Physical magnetic energy decomposes into its poloidal and toroidal integrals. -/
theorem magneticEnergy_eq_components (d : PhysicalData) (t : ℝ)
    (hp : Integrable (fun x : E 3 => ‖d.poloidalField t x‖ ^ 2) volume)
    (ha : Integrable (fun x : E 3 => ‖d.toroidalField t x‖ ^ 2) volume) :
    d.magneticEnergy t = d.poloidalEnergy3 t + d.toroidalEnergy3 t := by
  unfold magneticEnergy poloidalEnergy3 toroidalEnergy3
  calc
    (∫ x : E 3, ‖d.magneticField t x‖ ^ 2) =
        ∫ x : E 3, (‖d.poloidalField t x‖ ^ 2 + ‖d.toroidalField t x‖ ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall (magneticField_norm_sq d t))
    _ = _ := integral_add hp ha

end PhysicalData

end Cowling
