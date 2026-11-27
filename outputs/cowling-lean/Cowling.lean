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
public import Cowling.WeakEnergy

@[expose] public section

/-!
This is a partial formalization of `cowling-energy-proof.tex`.
The principal PDE theorem is a target, and its analytic bridges are not proved.
See README.md for the precise distinction between statements and checked proofs.
-/
