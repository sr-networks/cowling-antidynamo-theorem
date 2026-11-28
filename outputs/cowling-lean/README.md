# Cowling's theorem in Lean

This project contains a **partial, executable Lean formalization** of the classical and finite-energy weak results in `cowling-energy-proof.tex`. The note gives a handwritten proof of each theorem. The full PDE statements remain open formal targets in Lean.

The project uses Lean **4.35.0** and mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, which is the mathlib `v4.35.0` release.
The toolchain and all dependency revisions are pinned.

The build and axiom audit cover every theorem declared in the project modules. The verification record gives the count, foundational axioms and exact Lean source hashes. The source manifest identifies the corresponding revision of the mathematical note. [Verification record](verification.json) · [Source manifest](SOURCE.json)

## Run the checks

From this directory, run:

```sh
python3 check.py
```

The script uses the workspace-local toolchain installed for this investigation,
if it is available. Otherwise it uses `lake` on your PATH. A portable copy of the
project therefore needs the normal Lean installation, which respects `lean-toolchain`.
The official installation guide is <https://docs.lean-lang.org/lean4/doc/quickstart.html>.

With Lean already available, the equivalent commands are:

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The first two commands are needed when dependencies have not yet been installed.
The verification script writes `verification.log` and `verification.json`.
It rejects an audited proof containing `sorryAx` or an unexpected added axiom.

For interactive work, open this directory as a Lean project in an editor with
Lean support. Import `Cowling` in a new Lean file to use the definitions and lemmas.

## The finite-energy theorem

Section 8 of the research note states a uniform estimate for the total magnetic energy of each global Faraday energy solution. Its prefactor is proportional to the initial energy. Its scope includes all vacuum components of a smooth fixed conductor of revolution, spatially Lipschitz scalar diffusivity bounded above and away from zero, and the velocity bounds in Theorem 2. The coefficient functions can be measurable in time.

`Cowling/Weak.lean` represents magnetic fields and currents in mathlib's whole-space, vector-valued L² space. The predicate `CurlGraph` tests global divergence and curl using compactly supported smooth functions. The predicate `Solution` pairs the induction equation with every field in this graph. Its time pairing includes the vacuum. The geometry and coefficient predicates specify regular level-set boundaries, vacuum components, axial rotations, ellipticity and distributional spatial derivative bounds. They do not refer to a decay estimate.

The proposition `Cowling.Weak.WeakEnergyTheoremTarget` places the decay constants before the coefficients, initial fields and solutions. This encodes uniformity over data with the same geometry and bounds. The separate proposition `Cowling.Weak.WellPosednessTarget` specifies existence and uniqueness for compatible L² initial fields. Both are declarations of type `Prop`. Neither has a Lean proof yet.

For a bounded vacuum component $D$ separated from the axis, let $U=(-y,x,0)/(x^2+y^2)$. Its cavity moment is the volume integral of the scalar product of the magnetic field with $U$ in $D$. Lean proves that the regular conductor interface has zero volume and constructs a global test by taking the curl of a smooth cutoff logarithmic potential. The test equals $U$ in the chosen cavity, vanishes in the other vacuum components and has square-integrable current supported in the closed conductor. [Interface and cutoff proofs](Cowling/WeakBoundary.lean) · [Cavity test and flux proofs](Cowling/WeakCavity.lean)

For every weak solution and every pair of nonnegative endpoint times, `geometric_cavity_flux` equates the change in that moment to the integrated electromotive forcing minus the change of conductor storage. The moment is continuous in the physical L² norm. The sum of conductor storage and the cavity moment is absolutely continuous in time and has the electromotive pairing as its derivative almost everywhere. If the toroidal component has cavity amplitude $A$, its moment equals $A$ times the cavity capacity. Identifying that pointwise spatial mode for arbitrary axisymmetric weak fields remains a separate proof. The sum of the squared moments divided by their respective capacities is bounded by the energy in the union of the cavities. [Cavity balance and energy budget](Cowling/WeakCavity.lean)

The distributional curl graph is a closed linear subspace and determines the current uniquely for each admitted field. The initial compatibility conditions hold at every nonnegative solution time. Lean proves the Gårding inequality for the physical Faraday form with constants uniform over the coefficient class, and it proves the exact energy chain rule for forward time averages using the averaged current as an admissible test. [Curl graph](Cowling/WeakGraph.lean) · [Faraday form](Cowling/WeakForm.lean) · [Averaged energy identity](Cowling/WeakTime.lean)

The poloidal proof combines the manuscript's radial barrier $P$ with $Q=c\sqrt{r}/(1+r^2+z^2)$ in the single profile $H=PQ/(P+Q)$. The profile has finite cylindrical energy, is twice continuously differentiable at every positive radius and satisfies a uniform conductor damping inequality. Global integration by parts proves the comparison inequality across the conductor, exterior vacuum and cavities. Lean extends it to the closure of nonnegative smooth tests in the norm of both gradient components and the angular term. The theorem constructs the source for measurable, bounded conductor coefficients. Smooth finite-energy profiles belong to the signed energy space by cutting off at the axis and at infinity. For every signed energy jet the positive part lies in the closure of the smooth nonnegative tests. The form evaluated on the jet and its positive part equals the full squared energy of that positive part. [Barrier construction](Cowling/WeakTransmission.lean) · [Global Green identity](Cowling/WeakMeridian.lean) · [Positive parts](Cowling/WeakPositivePart.lean) · [Density and barrier differences](Cowling/WeakPoloidalDensity.lean)

For each physical field $B$, Lean constructs a unique cylindrical energy jet $u$ whose meridional curl has the same inner product as $B$ against every meridional energy curl. The inverse is bounded and the potential varies continuously with the magnetic field. The two weighted curl components are $-u_1$ and $u_0+u_2$, where the jet consists of the weighted radial derivative, axial derivative and angular term. Their squared physical norm is $2\pi$ times the sum of the three squared jet norms. The global curl relation identifies its Ampère pairing with the original current for every smooth compact profile in squared radius and height, including profiles meeting the axis. For every weak solution, the spatial barrier inequality holds with the positive part of the recovered jet above any real multiple of the barrier. [Cylindrical change of variables and variational potential](Cowling/WeakCylindrical.lean) · [Meridional curl and energy identity](Cowling/WeakMeridionalCurl.lean) · [Ampère identity and solution comparison test](Cowling/WeakPoloidalAmpere.lean)

A separate Cartesian construction recovers a coefficient $w$ for $(-yw,xw,0)$ from the original vertical magnetic field at every nonnegative time. The vertical curl identity holds for every smooth compact physical scalar test. Solenoidality gives the radial identity for every smooth compact profile of squared radius and height. Lean also identifies the full distributional curl of a potential for the orthogonal projection onto the closed span of compact azimuthal curls, and proves the corresponding projected energy–current identity. The physical identification needed to convert the variational potential estimates into decay of the whole meridional field remains open. [Cartesian recovery](Cowling/WeakPoloidalRecovery.lean) · [Radial identity and projected energy](Cowling/WeakMeridianPotential.lean)

The original Faraday equation gives a signed toroidal balance for every smooth matching test of the form $(-y\psi,x\psi,0)$. Its circulation is $r^2\psi$. For arbitrary prescribed values on a finite family of distinct bounded off-axis cavities, Lean constructs a single such test and applies the balance on every nonnegative time interval. The conductor pairing and the cavity moments have their physical three-dimensional normalization. The right side contains meridional transport, rotational shear in divergence form and both meridional components of the physical current. Lean proves the distributional radial and axial derivative identities for the toroidal amplitude across all interfaces. [Signed toroidal balance](Cowling/WeakToroidalBalance.lean) · [Construction of simultaneous cavity tests](Cowling/WeakToroidalTraces.lean)

For toroidal flux, the meridional measure is $dr\,dz/r$ in the fluid, with an atom of mass $h_j$ for each cavity. Lean proves the Fréchet derivative of regularized unsigned mass on this entire pivot, its time chain rule along differentiable pivot curves, and a two-sided bound on the change of regularized cavity storage for every original weak solution. The axis cutoff error vanishes even after time integration when the angular energy is integrable in space and time. Given the regularized scalar balance and the adjoint bulk and cavity bounds, Lean obtains the unsigned mass estimate on a time interval. An exponential transformation reduces the strict bulk weight inequality to a linear torsion supersolution. Constructing the required spatial profile with positive outward flux on every cavity remains open. [Mass regularization](Cowling/WeakToroidalMass.lean) · [Cavity flux and interval estimate](Cowling/WeakToroidalFlux.lean) · [Axis cutoff](Cowling/WeakToroidalAxis.lean) · [Adjoint weight](Cowling/WeakToroidalWeight.lean)

`Cowling/WeakEnergy.lean` proves the integrating-factor comparison for **absolutely continuous** energies with **almost-everywhere** differential inequalities. It proves the poloidal absorption estimate, one domination bound in the weak Kato calculation, and `energy_from_component_inequalities`, which derives the field bound on an interval from the two coupled energy inequalities and their source amplitudes.

The following analytic steps in the handwritten proof remain to be formalized.

1. Construct the variational solution for every compatible initial field, prove initial-data density and uniqueness, and derive the unaveraged energy and projection identities.
2. Identify the reconstructed cylindrical curl with the full physical meridional field, derive its conductor time evolution, prove its initial half-Hölder estimate and justify the time chain rule for the positive-part comparison.
3. Identify the physical cavity modes of arbitrary axisymmetric weak fields, extend the toroidal equation to its entire weighted form domain and split the shear into the interior and individual cavity sources under the stated coefficient bounds.
4. Construct the torsion profile with the required cavity traces and fluxes. Derive the regularized scalar balance using the nonlinear test at the time regularity supplied by the Faraday equation, and deduce finite angular energy from the physical curl.
5. Derive the toroidal interpolation bound and the strong dependence of energy solutions on the mollified coefficients. The checked comparison and limit theorems then apply.

## What has a Lean proof

| File | The checked mathematical content is as follows. |
| --- | --- |
| `Cowling/Energy.lean` | The file proves Young absorption, spectral coercivity, and the explicit reduction of the energy inequality. |
| `Cowling/ODE.lean` | The file proves the integrating-factor comparison and exponential decay for an exponentially forced differential inequality, including the resonant case. |
| `Cowling/Decay.lean` | The file proves decay under sums, products, squares and time shifts, the scalar closure of a supplied window-smoothing estimate, and extension over the initial time interval. |
| `Cowling/Reconstruction.lean` | The file proves poloidal–toroidal orthogonality and magnetic-energy decomposition from the actual Cartesian field formulas. |
| `Cowling/AuxiliaryCounterexample.lean` | The file proves the growing exponential profile, its derivative, its unboundedness, and the quadratic radial diffusivity calculation. |
| `Cowling/AuxiliaryPDE.lean` | The file checks the actual spatial divergence-form equation and vanishing Neumann derivative for that profile, including the reaction coefficient computed from Cartesian diffusivity derivatives on and off the axis. |
| `Cowling/Reduction.lean` | The file proves a conditional reduction from explicitly supplied analytic estimates to magnetic-energy decay. It also checks the combination of supplied uniform field and current estimates. |
| `Cowling/Weak.lean` | The file proves capacity and cavity-pairing identities, the single-cavity Faraday balance, and passage of uniform energy decay to a strong limit. |
| `Cowling/WeakBoundary.lean` | A regular interface has zero volume and the component geometry supplies smooth cavity cutoffs. |
| `Cowling/WeakCalculus.lean` | Global integration by parts on smooth tests identifies the distributional gradient and curl pairings used in the cavity construction. |
| `Cowling/WeakCavity.lean` | A global admissible test selects one cavity. Its moment obeys the integrated Faraday law, and the finite family obeys an energy bound. |
| `Cowling/WeakGraph.lean` | The curl graph is closed, the field determines its current, and time averages are admissible tests. |
| `Cowling/WeakForm.lean` | The physical Faraday form satisfies a uniform Gårding inequality and gives exact finite-increment energy identities. |
| `Cowling/WeakTime.lean` | Forward time averages satisfy an exact energy chain rule and recover the original field and current at their respective continuity and Lebesgue times. |
| `Cowling/WeakBarrier.lean` | The radial poloidal comparison profile has a positive uniform conductor rate and is superharmonic in vacuum. |
| `Cowling/WeakEnergy.lean` | The file proves comparison for weak energy profiles, absorption, domination of the regularization defect and a conditional estimate for the coupled energies. |

The precise list of audited declarations is in `Audit.lean`. The build and axiom
audit check these proofs against mathlib. They do not prove the hypotheses of a
conditional theorem.

For example, `Cowling.energy_expUpperBoundFrom` is a genuine theorem that derives
decay from the scalar source bound, differentiable energy profile, Sobolev inequality,
Cauchy–Schwarz inequality and energy differential inequality. The differential
inequality is a hypothesis of that theorem. Its derivation from the PDE is not
silently assumed to be a Lean theorem.

## What is translated as a definition or target

`Cowling/Model.lean` defines actual Euclidean differential operators, the physical
and lifted magnetic fields, velocity, real energy integrals, induction equations,
vacuum equations, transmission predicates, spatial coefficient bounds, cavity
capacity integrals and parametrized Faraday flux integrals.

`Cowling.EnergyConclusion d` states exponential magnetic-energy decay for the data
`d`, including finiteness of the energy integral at every nonnegative time.
`Cowling.StrongConclusion d` states uniform exponential bounds for the magnetic
field and one-sided conductor current for times at least two.
`Cowling.NoteTheorem1Target d` is the conjunction of these conclusions. **It is a
target proposition, not a theorem asserting that physical solutions satisfy it.**

The classical model in `Cowling/Model.lean` is a partial specification. The complete
smooth-boundary geometry, identification and orientation of all vacuum components,
exterior asymptotics, and the exact mixed space-time regularity hypotheses have
not yet been encoded. The equivalence of the physical vector induction equation
and the lifted scalar equations also remains to be proved. Accordingly there is
no claim that the current formal hypotheses are already identical to every
hypothesis of the handwritten theorem or of Kaiser and Tilgner's paper.

## Analytic proofs that remain for the classical theorem

The following work is required before this becomes a Lean proof of Cowling's theorem.

1. The transmission maximum principle and scalar barrier estimate must be proved.
2. The global energy identities, including cancellation at interfaces and the
   limits at infinity and on the axis, must be proved.
3. The restricted Sobolev inequality and interpolation estimate must be connected
   to the actual lifted energy integrals.
4. The adjoint weight must be constructed, and its boundary and axis properties
   must be proved.
5. The Kato inequality, cavity flux cancellation and weighted-mass decay must be
   proved from the coupled conductor and Faraday equations.
6. The parabolic window-smoothing bound must be proved. The current
   `window_smoothing` field is an explicit assumption.
7. The exterior Dirichlet-to-Neumann boundary identity, its quantitative
   Calderón–Zygmund estimates, and the feedback Moser iteration must be proved.
8. The toroidal parabolic boundary regularity estimate must be proved.
9. The complete geometry and regularity hypotheses must be stated and connected
   to these estimates without adding unjustified assumptions.

In particular, `EnergyAnalyticEstimates.mass_decay` assumes weighted-mass decay.
The project does not derive it from the Kato inequality. Similarly,
`strong_conclusion_of_uniform_estimates` only puts already supplied bounds on the
full field and full current under common constants. It is not the missing
regularity proof.

No local declaration uses `axiom`, `sorry` or `admit` to fill these gaps. The gaps
remain explicit hypotheses or unproved target propositions. Consequently a clean
axiom audit is useful but does **not** establish that the full PDE theorem has
been formalized.

## Details that matter for fidelity

Both the revised note and Lean define the five-dimensional conductor through its physical three-dimensional meridional slice, including interior axis points.

Real integrals in Lean are totalized, so a nonintegrable function can otherwise
produce a misleading numerical integral. Integrability is explicitly required
where these integrals represent energies, capacities and fluxes.

The global magnetic field is distinguished from smooth conductor extensions.
This permits the current at an interface to mean the conductor-side derivative,
rather than the derivative of a globally continuous field whose derivative jumps.

Spatial coefficient bounds contain no uniform bound on coefficient time
derivatives. The current formalization does not assert that weaker solution
regularity is automatically sufficient.

The auxiliary counterexample is a check of a precisely written reaction–diffusion
equation and an unbounded solution. It does not by itself certify every geometric
and regularity hypothesis of the published auxiliary theorem. The source audit
also distinguishes the inspected arXiv manuscript from the uninspected final
journal proof. The growing profile is an auxiliary weight, not a magnetic field;
these results do not refute Cowling's theorem.

## Classical poloidal estimates

The next substantive goal is to construct `PoloidalAnalyticEstimates d` from
the poloidal transmission problem and its physical assumptions. Once that
construction exists, `poloidal_decay_of_analytic_estimates` already supplies its
energy-decay consequence. Constructing `EnergyAnalyticEstimates` and proving the
two uniform component estimates are further explicit goals.
