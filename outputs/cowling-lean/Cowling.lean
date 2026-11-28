module

public import Cowling.Model
public import Cowling.Decay
public import Cowling.Energy
public import Cowling.ODE
public import Cowling.Reconstruction
public import Cowling.Reduction
public import Cowling.AuxiliaryCounterexample
public import Cowling.AuxiliaryPDE
public import Cowling.Weak
public import Cowling.WeakBarrier
public import Cowling.WeakBoundary
public import Cowling.WeakCalculus
public import Cowling.WeakCavity
public import Cowling.WeakForm
public import Cowling.WeakGraph
public import Cowling.WeakTime
public import Cowling.WeakEnergy
public import Cowling.WeakTransmission
public import Cowling.WeakMeridian
public import Cowling.WeakBarrierEnergy
public import Cowling.WeakPoloidalTests
public import Cowling.WeakPotential
public import Cowling.WeakPoloidalRecovery
public import Cowling.WeakPositivePart
public import Cowling.WeakMeridionalCurl
public import Cowling.WeakPoloidalDensity
public import Cowling.WeakCylindrical
public import Cowling.WeakMeridianPotential
public import Cowling.WeakPoloidalAmpere
public import Cowling.WeakToroidalMass
public import Cowling.WeakToroidalFlux
public import Cowling.WeakToroidalBalance
public import Cowling.WeakToroidalTraces
public import Cowling.WeakToroidalAxis
public import Cowling.WeakToroidalWeight
public import Cowling.WeakMeridionalProjection
public import Cowling.WeakRotation
public import Cowling.WeakStreamPrimitive
public import Cowling.WeakSmoothRecovery
public import Cowling.WeakSpatialSmoothing
public import Cowling.WeakFieldRecovery
public import Cowling.WeakPositiveTime
public import Cowling.WeakConductorEvolution
public import Cowling.WeakToroidalTime
public import Cowling.WeakToroidalCurrent
public import Cowling.WeakPhysicalToroidalMass
public import Cowling.WeakVacuumCirculation
public import Cowling.WeakPoloidalTimeEquation
public import Cowling.WeakFaradaySource
public import Cowling.WeakCavityWeightDamping
public import Cowling.WeakToroidalRemainder
public import Cowling.WeakSignedRotation
public import Cowling.WeakTorsionSign
public import Cowling.WeakWallDiffusion
public import Cowling.WeakTemporalTorsion
public import Cowling.WeakTorsionJump
public import Cowling.WeakNonlinearRotation
public import Cowling.WeakRotationExtension
public import Cowling.WeakAngularExtension
public import Cowling.WeakEnergyAmpere
public import Cowling.WeakPoloidalIdentification
public import Cowling.WeakPoloidalBarrierTime
public import Cowling.WeakPoloidalStart
public import Cowling.WeakTransportDecay
public import Cowling.WeakCoefficientLimit
public import Cowling.WeakApproximationDecay
public import Cowling.WeakScalarEnergyClosure
public import Cowling.WeakMeanFlowDecay
public import Cowling.WeakGeneralPoloidalBarrier
public import Cowling.WeakUniformMagneticEnergy
public import Cowling.WeakToroidalInitialDensity
public import Cowling.WeakInitialApproximation

@[expose] public section

/-!
This is a partial formalization of `cowling-energy-proof.tex`.
The package proves meridional exponential decay and a uniform total-energy bound
for every allowed weak solution, and existence and uniqueness for every compatible
initial field. Uniform exponential decay of the full energy remains a target.
-/
