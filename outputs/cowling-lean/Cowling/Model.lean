module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Differential and integral objects for the Cowling research note

This file specifies actual fields, derivatives, integrals, and evolution equations.
It does not prove that solutions of those equations have the analytic estimates used
in the research note. In particular, it does not formalize smooth-domain geometry,
the completeness and orientation of the cavity boundary curves, exterior asymptotics,
the maximum principles, or any parabolic or elliptic regularity theorem.

The global physical potentials are separated from chosen conductor extensions.
Derivatives of the latter represent one-sided conductor derivatives at an interface.
This avoids differentiating a globally continuous field across a jump in its current.
All derivatives below are mathlib derivatives, which are total functions. A later PDE
theorem must therefore impose the required differentiability and transmission
hypotheses; the equations alone do not imply that those hypotheses hold.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace Cowling

/-- `E n` is real Euclidean space with `n` Cartesian coordinates. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `spatialPartial i f` is the actual Fréchet derivative of `f` in coordinate direction `i`. -/
def spatialPartial {n : ℕ} (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- `gradient f` collects the Cartesian partial derivatives of `f`. -/
def gradient {n : ℕ} (f : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i => spatialPartial i f x)

/-- `laplacian f` is the sum of the second Cartesian partial derivatives of `f`. -/
def laplacian {n : ℕ} (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, spatialPartial i (spatialPartial i f) x

/-- `divergence F` is the sum of the Cartesian component derivatives of `F`. -/
def divergence {n : ℕ} (F : E n → E n) (x : E n) : ℝ :=
  ∑ i : Fin n, spatialPartial i (fun y => F y i) x

/-- `dot u v` is the Cartesian dot product of two real Euclidean vectors. -/
def dot {n : ℕ} (u v : E n) : ℝ := ∑ i : Fin n, u i * v i

/-- `curl3 F` is the usual three-dimensional Cartesian curl of `F`. -/
def curl3 (F : E 3 → E 3) (x : E 3) : E 3 :=
  !₂[spatialPartial 1 (fun y => F y 2) x - spatialPartial 2 (fun y => F y 1) x,
     spatialPartial 2 (fun y => F y 0) x - spatialPartial 0 (fun y => F y 2) x,
     spatialPartial 0 (fun y => F y 1) x - spatialPartial 1 (fun y => F y 0) x]

/-- `cross3 u v` is the usual Cartesian cross product in physical space. -/
def cross3 (u v : E 3) : E 3 :=
  !₂[u 1 * v 2 - u 2 * v 1,
     u 2 * v 0 - u 0 * v 2,
     u 0 * v 1 - u 1 * v 0]

/-- `rhoSquared3 x` is the squared physical cylindrical radius. -/
def rhoSquared3 (x : E 3) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- `rhoSquared5 x` is the squared cylindrical radius in the five-dimensional lift. -/
def rhoSquared5 (x : E 5) : ℝ := ∑ i : Fin 4, x i.castSucc ^ 2

/-- `rho5 x` is the nonnegative cylindrical radius in the five-dimensional lift. -/
def rho5 (x : E 5) : ℝ := Real.sqrt (rhoSquared5 x)

/-- `meridian5 x` is the radius and axial coordinate of a lifted point. -/
def meridian5 (x : E 5) : E 2 := !₂[rho5 x, x 4]

/-- `meridionalPoint p` embeds a meridional pair as a point of the five-dimensional lift. -/
def meridionalPoint (p : E 2) : E 5 := !₂[p 0, 0, 0, 0, p 1]

/-- `physicalSlice x` chooses a three-dimensional representative, including points on the axis. -/
def physicalSlice (x : E 5) : E 3 := !₂[rho5 x, 0, x 4]

/-- `liftPhysical x` embeds physical Cartesian space into the five-dimensional lift. -/
def liftPhysical (x : E 3) : E 5 := !₂[x 0, x 1, 0, 0, x 2]

/-- `radialEuler f` is the radial Euler derivative in the first four lifted coordinates. -/
def radialEuler (f : E 5 → ℝ) (x : E 5) : ℝ :=
  ∑ i : Fin 4, x i.castSucc * spatialPartial i.castSucc f x

/-- `Axisymmetric5 f` says that `f` depends only on cylindrical radius and axial coordinate. -/
def Axisymmetric5 (f : E 5 → ℝ) : Prop :=
  ∀ x y, rhoSquared5 x = rhoSquared5 y → x 4 = y 4 → f x = f y

/-- `PhysicalData` stores fields and chosen conductor extensions, without asserting a PDE theorem. -/
structure PhysicalData where
  conductor : Set (E 3)
  w : ℝ → E 5 → ℝ
  q : ℝ → E 5 → ℝ
  wInterior : ℝ → E 5 → ℝ
  qInterior : ℝ → E 5 → ℝ
  eta : ℝ → E 5 → ℝ
  a : ℝ → E 5 → ℝ
  vz : ℝ → E 5 → ℝ
  omega : ℝ → E 5 → ℝ

namespace PhysicalData

/-- `conductor5` is the axis-completed lift derived from the physical conductor. -/
def conductor5 (d : PhysicalData) : Set (E 5) :=
  physicalSlice ⁻¹' d.conductor

/-- `conductor2` is the positive-radius meridional section of the conductor. -/
def conductor2 (d : PhysicalData) : Set (E 2) :=
  {p | 0 < p 0 ∧ (!₂[p 0, 0, p 1] : E 3) ∈ d.conductor}

/-- `GeometryBasics` records basic conductor geometry, without claiming a smooth-boundary encoding. -/
structure GeometryBasics (d : PhysicalData) : Prop where
  isOpen : IsOpen d.conductor
  bounded : Bornology.IsBounded d.conductor
  connected : IsConnected d.conductor
  axisymmetric : ∀ x y : E 3, rhoSquared3 x = rhoSquared3 y → x 2 = y 2 →
    (x ∈ d.conductor ↔ y ∈ d.conductor)

/-- `liftedVelocity` is the meridional velocity appearing in the five-dimensional equation. -/
def liftedVelocity (d : PhysicalData) (t : ℝ) (x : E 5) : E 5 :=
  !₂[d.a t x * x 0, d.a t x * x 1, d.a t x * x 2,
     d.a t x * x 3, d.vz t x]

/-- `physicalVelocity` includes both the meridional and azimuthal physical velocity. -/
def physicalVelocity (d : PhysicalData) (t : ℝ) (x : E 3) : E 3 :=
  let y := liftPhysical x
  !₂[d.a t y * x 0 - d.omega t y * x 1,
     d.a t y * x 1 + d.omega t y * x 0, d.vz t y]

/-- `poloidalFrom u` reconstructs the poloidal field from a chosen lifted potential. -/
def poloidalFrom (u : E 5 → ℝ) (x : E 3) : E 3 :=
  let y := liftPhysical x
  !₂[-x 0 * spatialPartial 4 u y, -x 1 * spatialPartial 4 u y,
     2 * u y + x 0 * spatialPartial 0 u y + x 1 * spatialPartial 1 u y]

/-- `toroidalFrom u` reconstructs the toroidal field without division by the radius. -/
def toroidalFrom (u : E 5 → ℝ) (x : E 3) : E 3 :=
  let y := liftPhysical x
  !₂[-x 1 * u y, x 0 * u y, 0]

/-- `poloidalField` is the global physical poloidal magnetic field. -/
def poloidalField (d : PhysicalData) (t : ℝ) : E 3 → E 3 := poloidalFrom (d.w t)

/-- `toroidalField` is the global physical toroidal magnetic field. -/
def toroidalField (d : PhysicalData) (t : ℝ) : E 3 → E 3 := toroidalFrom (d.q t)

/-- `magneticField` is the sum of the two global physical magnetic fields. -/
def magneticField (d : PhysicalData) (t : ℝ) (x : E 3) : E 3 :=
  d.poloidalField t x + d.toroidalField t x

/-- `interiorMagneticField` uses the chosen conductor extensions for one-sided derivatives. -/
def interiorMagneticField (d : PhysicalData) (t : ℝ) (x : E 3) : E 3 :=
  poloidalFrom (d.wInterior t) x + toroidalFrom (d.qInterior t) x

/-- `conductorCurrent` is the actual curl of the chosen conductor field extension. -/
def conductorCurrent (d : PhysicalData) (t : ℝ) : E 3 → E 3 :=
  curl3 (d.interiorMagneticField t)

/-- `InductionEquation` states the physical interior induction equation using actual derivatives.
Its equivalence with the lifted scalar equations is not proved in this file. -/
def InductionEquation (d : PhysicalData) : Prop :=
  ∀ t, 0 < t → ∀ x ∈ d.conductor,
    deriv (fun s => d.magneticField s x) t =
      -curl3 (fun y => d.eta t (liftPhysical y) • curl3 (d.magneticField t) y) x +
      curl3 (fun y => cross3 (d.physicalVelocity t y) (d.magneticField t y)) x

/-- `MagneticDivergenceFree` states the classical divergence condition in the open conductor. -/
def MagneticDivergenceFree (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t → ∀ x ∈ d.conductor, divergence (d.magneticField t) x = 0

/-- `VacuumMagneticEquations` states the classical curl and divergence conditions in open vacuum. -/
def VacuumMagneticEquations (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t → ∀ x, x ∉ closure d.conductor →
    curl3 (d.magneticField t) x = 0 ∧ divergence (d.magneticField t) x = 0

/-- `HasFiniteMagneticEnergy` supplies the integrability needed by the real energy integral. -/
def HasFiniteMagneticEnergy (d : PhysicalData) (t : ℝ) : Prop :=
  Integrable (fun x : E 3 => ‖d.magneticField t x‖ ^ 2) volume

/-- `magneticEnergy` is the real energy integral; it is used only with its integrability guard. -/
def magneticEnergy (d : PhysicalData) (t : ℝ) : ℝ :=
  ∫ x : E 3, ‖d.magneticField t x‖ ^ 2

/-- `poloidalEnergy5` is the global lifted Dirichlet energy used in the note. -/
def poloidalEnergy5 (d : PhysicalData) (t : ℝ) : ℝ :=
  ∫ x : E 5, ‖gradient (d.w t) x‖ ^ 2

/-- `poloidalDissipation5` is the conductor integral of the squared lifted Laplacian. -/
def poloidalDissipation5 (d : PhysicalData) (t : ℝ) : ℝ :=
  ∫ x in d.conductor5, (laplacian (d.wInterior t) x) ^ 2

/-- `HasFiniteLiftedEnergies` guards the two auxiliary real integrals used in energy estimates. -/
def HasFiniteLiftedEnergies (d : PhysicalData) (t : ℝ) : Prop :=
  Integrable (fun x : E 5 => ‖gradient (d.w t) x‖ ^ 2) volume ∧
    IntegrableOn (fun x : E 5 => (laplacian (d.wInterior t) x) ^ 2) d.conductor5

/-- `InteriorExtensionsAgree` specifies equality of the extensions on the conductor closure. -/
def InteriorExtensionsAgree (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t → ∀ x ∈ closure d.conductor5,
    d.wInterior t x = d.w t x ∧ d.qInterior t x = d.q t x

/-- `TransmissionRegularity` specifies global first-order poloidal matching and toroidal continuity. -/
def TransmissionRegularity (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t → ContDiff ℝ 1 (d.w t) ∧ Continuous (d.q t)

/-- `InteriorClassicalRegularity` makes the derivatives in the interior PDE predicates meaningful.
It does not supply the stronger mixed derivatives or boundary regularity used by the
unformalized analytic proof. -/
def InteriorClassicalRegularity (d : PhysicalData) : Prop :=
  ∀ t, 0 < t →
    ContDiffOn ℝ 2 (d.wInterior t) d.conductor5 ∧
    ContDiffOn ℝ 2 (d.qInterior t) d.conductor5 ∧
    (∀ x ∈ d.conductor5, DifferentiableAt ℝ (fun s => d.wInterior s x) t) ∧
    (∀ x ∈ d.conductor5, DifferentiableAt ℝ (fun s => d.qInterior s x) t)

/-- `AxisymmetricData` specifies the scalar symmetries used in the lifted representation. -/
def AxisymmetricData (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t →
    Axisymmetric5 (d.w t) ∧ Axisymmetric5 (d.q t) ∧
    Axisymmetric5 (d.wInterior t) ∧ Axisymmetric5 (d.qInterior t) ∧
    Axisymmetric5 (d.eta t) ∧ Axisymmetric5 (d.a t) ∧
    Axisymmetric5 (d.vz t) ∧ Axisymmetric5 (d.omega t)

/-- `etaRadialQuotient` represents `eta_rho / rho`, with its smooth radial value on the axis. -/
def etaRadialQuotient (d : PhysicalData) (t : ℝ) (x : E 5) : ℝ :=
  if rhoSquared5 x = 0 then spatialPartial 0 (spatialPartial 0 (d.eta t)) x
  else radialEuler (d.eta t) x / rhoSquared5 x

/-- `forcing5` is the lifted poloidal forcing, written without an axis division. -/
def forcing5 (d : PhysicalData) (t : ℝ) (x : E 5) : ℝ :=
  -spatialPartial 4 (d.wInterior t) x * radialEuler (d.omega t) x +
    (2 * d.wInterior t x + radialEuler (d.wInterior t) x) * spatialPartial 4 (d.omega t) x

/-- `toroidalReaction` is the expanded zeroth-order coefficient of the lifted toroidal equation. -/
def toroidalReaction (d : PhysicalData) (t : ℝ) (x : E 5) : ℝ :=
  divergence (d.liftedVelocity t) x - 2 * d.a t x - 2 * d.etaRadialQuotient t x

/-- `PoloidalEquation` is the actual lifted conductor equation at positive times. -/
def PoloidalEquation (d : PhysicalData) : Prop :=
  ∀ t, 0 < t → ∀ x ∈ d.conductor5,
    deriv (fun s => d.wInterior s x) t =
      d.eta t x * laplacian (d.wInterior t) x -
      dot (d.liftedVelocity t x) (gradient (d.wInterior t) x) -
      2 * d.a t x * d.wInterior t x

/-- `VacuumHarmonicity` states the actual harmonic equation in the open vacuum. -/
def VacuumHarmonicity (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t → ∀ x, x ∉ closure d.conductor5 → laplacian (d.w t) x = 0

/-- `ToroidalEquation` is the actual divergence-form lifted conductor equation. -/
def ToroidalEquation (d : PhysicalData) : Prop :=
  ∀ t, 0 < t → ∀ x ∈ d.conductor5,
    deriv (fun s => d.qInterior s x) t -
      divergence (fun y => d.eta t y • gradient (d.qInterior t) y) x +
      dot (d.liftedVelocity t x) (gradient (d.qInterior t) x) +
      d.toroidalReaction t x * d.qInterior t x = d.forcing5 t x

/-- `meridionalB` is the physical poloidal field in positive-radius meridional coordinates. -/
def meridionalB (d : PhysicalData) (t : ℝ) (p : E 2) : E 2 :=
  let y := meridionalPoint p
  !₂[-p 0 * spatialPartial 4 (d.wInterior t) y,
     2 * d.wInterior t y + p 0 * spatialPartial 0 (d.wInterior t) y]

/-- `toroidalScalar` is the physical azimuthal field component in the conductor. -/
def toroidalScalar (d : PhysicalData) (t : ℝ) (p : E 2) : ℝ :=
  p 0 * d.qInterior t (meridionalPoint p)

/-- `toroidalFlux` is the conductor flux in the meridional toroidal-field equation. -/
def toroidalFlux (d : PhysicalData) (t : ℝ) (p : E 2) : E 2 :=
  let y := meridionalPoint p
  let b := d.toroidalScalar t p
  d.eta t y • gradient (d.toroidalScalar t) p +
    !₂[(d.eta t y / p 0 - d.a t y * p 0) * b, -d.vz t y * b]

/-- `sourceFlux` is the meridional flux whose boundary integral forces a cavity node. -/
def sourceFlux (d : PhysicalData) (t : ℝ) (p : E 2) : E 2 :=
  (p 0 * d.omega t (meridionalPoint p)) • d.meridionalB t p

/-- `UniformFieldCurrentBound` is a pointwise statement, including one-sided conductor current. -/
def UniformFieldCurrentBound (d : PhysicalData) (C sigma : ℝ) : Prop :=
  ∀ t, 2 ≤ t →
    (∀ x, ‖d.magneticField t x‖ ≤ C * Real.exp (-sigma * t)) ∧
    (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ C * Real.exp (-sigma * t))

/-- `MagneticEnergyBound` includes integrability, so a totalized integral cannot fake decay. -/
def MagneticEnergyBound (d : PhysicalData) (C sigma : ℝ) : Prop :=
  ∀ t, 0 ≤ t → d.HasFiniteMagneticEnergy t ∧
    d.magneticEnergy t ≤ C * Real.exp (-sigma * t)

end PhysicalData

/-- `SpatialC2BoundOn` bounds actual spatial partials and assumes their spatial smoothness. -/
def SpatialC2BoundOn {n : ℕ} (f : E n → ℝ) (s : Set (E n)) (K : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x ∈ s,
    |f x| ≤ K ∧ (∀ i, |spatialPartial i f x| ≤ K) ∧
    (∀ i j, |spatialPartial i (spatialPartial j f) x| ≤ K)

/-- `UniformSpatialBounds` imposes no bound on a coefficient's temporal derivatives.
The global spatial smoothness here describes chosen extensions; a full equivalence
with the note's smoothness hypotheses has not been formalized. -/
structure UniformSpatialBounds (d : PhysicalData) (eta0 eta1 K : ℝ) : Prop where
  eta0_pos : 0 < eta0
  bound_nonneg : 0 ≤ K
  ellipticity : ∀ t, 0 ≤ t → ∀ x ∈ closure d.conductor5,
    eta0 ≤ d.eta t x ∧ d.eta t x ≤ eta1
  eta_c2 : ∀ t, 0 ≤ t → SpatialC2BoundOn (d.eta t) (closure d.conductor5) K
  a_c2 : ∀ t, 0 ≤ t → SpatialC2BoundOn (d.a t) (closure d.conductor5) K
  velocity_c2 : ∀ t, 0 ≤ t → ∀ i : Fin 5,
    SpatialC2BoundOn (fun x => d.liftedVelocity t x i) (closure d.conductor5) K
  eta_axis_quotient : ∀ t, 0 ≤ t → ∀ x ∈ closure d.conductor5,
    |d.etaRadialQuotient t x| ≤ K
  omega_gradient : ∀ t, 0 ≤ t → ∀ x ∈ closure d.conductor5,
    ‖gradient (d.omega t) x‖ ≤ K

/-- `CavityFamily` stores proposed cavity sections and parametrized boundary curves.
It does not assert that the sections are actual vacuum components or that the curves
are correctly oriented and exhaust their boundaries. Those geometric obligations
remain outside this partial specification. Multiple boundary curves are allowed. -/
structure CavityFamily where
  count : ℕ
  crossSection : Fin count → Set (E 2)
  amplitude : Fin count → ℝ → ℝ
  curveCount : Fin count → ℕ
  curve : (j : Fin count) → Fin (curveCount j) → ℝ → E 2

/-- `loopFluxIntegrand` is the usual Cartesian flux integrand for an oriented planar curve. -/
def loopFluxIntegrand (F : E 2 → E 2) (gamma : ℝ → E 2) (s : ℝ) : ℝ :=
  F (gamma s) 0 * deriv (fun u => gamma u 1) s -
    F (gamma s) 1 * deriv (fun u => gamma u 0) s

/-- `LoopFluxIntegrable` rules out a totalized zero integral for an undefined curve flux. -/
def LoopFluxIntegrable (F : E 2 → E 2) (gamma : ℝ → E 2) : Prop :=
  IntegrableOn (loopFluxIntegrand F gamma) (Icc (0 : ℝ) 1)

/-- `loopFlux` is the actual parametrized outward flux for a positively oriented boundary curve. -/
def loopFlux (F : E 2 → E 2) (gamma : ℝ → E 2) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, loopFluxIntegrand F gamma s

namespace CavityFamily

/-- `capacity j` is the actual meridional integral of the reciprocal radius in cavity `j`. -/
def capacity (c : CavityFamily) (j : Fin c.count) : ℝ :=
  ∫ p in c.crossSection j, (p 0)⁻¹

/-- `FinitePositiveCapacities` guards the real capacity integral and records its positivity. -/
def FinitePositiveCapacities (c : CavityFamily) : Prop :=
  ∀ j, IntegrableOn (fun p : E 2 => (p 0)⁻¹) (c.crossSection j) ∧ 0 < c.capacity j

/-- `boundaryFlux` sums the actual curve fluxes assigned to one cavity. -/
def boundaryFlux (c : CavityFamily) (j : Fin c.count) (F : E 2 → E 2) : ℝ :=
  ∑ k : Fin (c.curveCount j), loopFlux F (c.curve j k)

/-- `FaradayEquation` is the actual cavity circulation ODE for the assigned curves.
Its use as a physical boundary law additionally requires the unformalized geometric
orientation and trace properties described above. -/
def FaradayEquation (c : CavityFamily) (d : PhysicalData) : Prop :=
  c.FinitePositiveCapacities ∧ ∀ j t, 0 < t →
    DifferentiableAt ℝ (c.amplitude j) t ∧
    (∀ k, LoopFluxIntegrable (d.toroidalFlux t) (c.curve j k) ∧
      LoopFluxIntegrable (d.sourceFlux t) (c.curve j k)) ∧
    c.capacity j * deriv (c.amplitude j) t =
      c.boundaryFlux j (d.toroidalFlux t) + c.boundaryFlux j (d.sourceFlux t)

/-- `VacuumToroidalValues` specifies the physical global potential in the assigned vacuum sections. -/
def VacuumToroidalValues (c : CavityFamily) (d : PhysicalData) : Prop :=
  ∀ t, 0 ≤ t → ∀ x, x ∉ closure d.conductor5 →
    (∀ j, meridian5 x ∈ c.crossSection j →
      d.q t x = c.amplitude j t / rhoSquared5 x) ∧
    ((∀ j, meridian5 x ∉ c.crossSection j) → d.q t x = 0)

end CavityFamily

end Cowling
