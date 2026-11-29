# Cowling's theorem in Lean

Lean proves **Theorem 2** of `cowling-energy-proof.tex` for the global Faraday problem. It gives existence and uniqueness for every compatible axisymmetric initial field and uniform exponential decay of the total magnetic energy. For classical Theorem 1, Lean proves energy decay and a unit-time estimate for the poloidal current on the physical conductor under explicit coefficient, regularity and oriented cavity assumptions. The pointwise field and current estimates remain partial. [Theorem 2](Cowling/WeakEnergyTheorem.lean) · [Classical energy and current estimates](Cowling/ClassicalScalarEnergy.lean)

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

The proposition `Cowling.Weak.WeakEnergyTheoremTarget` places the decay constants before the coefficients, initial fields and solutions. This encodes uniformity over data with the same geometry and bounds. The separate proposition `Cowling.Weak.WellPosednessTarget` specifies existence and uniqueness for compatible L² initial fields. The audit checks `weak_theorem_two` against the conjunction of these two propositions. [Formal hypotheses and statements](Cowling/Weak.lean) · [Proof](Cowling/WeakEnergyTheorem.lean)

Lean constructs a unique global weak solution for every initial field in the $L^2(\mathbb R^3)$ closure of the magnetic fields in the curl graph. The coefficients can vary measurably in time. The construction proves coercivity for the physical Faraday form, solves the integrated time equation by Hilbert-space duality, and recovers a magnetic field that is continuous in the whole-space energy norm at both endpoints of each interval. The resulting solution satisfies the original integrated Faraday law for every global test, including tests with nonzero cavity circulation. Every existing solution has initial data in this closure, so its initial field can be used with any other admissible coefficients. Every distributionally compatible datum belongs to this closure, including fields with tangential jumps at the initial time. A smooth deformation moves the entire closed exterior into open vacuum. Mollification at a common clearance scale and pullback as a differential one-form produce smooth fields whose curl vanishes outside the conductor. The fields converge in whole-space magnetic norm, and solenoidal projection preserves their curl and contracts their distance to the initial datum. The density argument works for arbitrary compatible fields. [Global evolution](Cowling/WeakGlobalExistence.lean) · [Wall deformation](Cowling/WeakVacuumDeformation.lean) · [Magnetic pullback](Cowling/WeakMagneticPullback.lean) · [Initial density and well-posedness](Cowling/WeakInitialApproximation.lean)

For a bounded vacuum component $D$ separated from the axis, let $U=(-y,x,0)/(x^2+y^2)$. Its cavity moment is the volume integral of the scalar product of the magnetic field with $U$ in $D$. Lean proves that the regular conductor interface has zero volume and constructs a global test by taking the curl of a smooth cutoff logarithmic potential. The test equals $U$ in the chosen cavity, vanishes in the other vacuum components and has square-integrable current supported in the closed conductor. [Interface and cutoff proofs](Cowling/WeakBoundary.lean) · [Cavity test and flux proofs](Cowling/WeakCavity.lean)

For every weak solution and every pair of nonnegative endpoint times, `geometric_cavity_flux` equates the change in the cavity moment to the integrated electromotive forcing minus the change of conductor storage. The sum of conductor storage and the moment is absolutely continuous in time. The sum of the squared moments divided by their respective capacities is bounded by the energy in the union of the cavities. [Cavity balance and energy budget](Cowling/WeakCavity.lean)

For every axisymmetric $L^2$ field with distributional curl zero in the open vacuum and global divergence zero, `vacuum_circulation_constant` proves that $A=\rho B_\phi$ is constant almost everywhere on each connected open vacuum component. Mollification inside the vacuum gives zero gradient of circulation locally, and connectedness identifies the local constants. Every component meeting the axis has zero circulation. An unbounded component of a bounded conductor meets the axis. On each bounded off-axis cavity, the true amplitude of a rotation-symmetric weak solution equals its continuous cavity moment divided by its positive capacity, including at time zero. [Vacuum circulation, exterior and cavity storage](Cowling/WeakVacuumCirculation.lean)

The exact unaveraged total energy identity and the Gårding estimate prove uniqueness throughout the finite-energy class. Axial rotations commute with the spatial probes, the curl graph and the physical induction equation. Uniqueness then propagates axial symmetry from the initial field to every nonnegative time. [Uniqueness](Cowling/WeakUniqueness.lean) · [Rotation of the curl graph](Cowling/WeakRotationCovariance.lean) · [Propagation of initial symmetry](Cowling/WeakSolutionSymmetry.lean)

The distributional curl graph is a closed linear subspace and determines the current uniquely for each admitted field. The initial compatibility conditions hold at every nonnegative solution time. Lean proves the Gårding inequality for the physical Faraday form with constants uniform over the coefficient class, and it proves the exact energy chain rule for forward time averages using the averaged current as an admissible test. [Curl graph](Cowling/WeakGraph.lean) · [Faraday form](Cowling/WeakForm.lean) · [Averaged energy identity](Cowling/WeakTime.lean)

The poloidal proof combines the manuscript's radial barrier $P$ with $Q=c\sqrt{r}/(1+r^2+z^2)$ in the single profile $H=PQ/(P+Q)$. The profile has finite cylindrical energy, is twice continuously differentiable at every positive radius and satisfies a uniform conductor damping inequality. Global integration by parts proves the comparison inequality across the conductor, exterior vacuum and cavities. Lean extends it to the closure of nonnegative smooth tests in the norm of both gradient components and the angular term. The theorem constructs the source for measurable, bounded conductor coefficients. Smooth finite-energy profiles belong to the signed energy space by cutting off at the axis and at infinity. For every signed energy jet the positive part lies in the closure of the smooth nonnegative tests. The form evaluated on the jet and its positive part equals the full squared energy of that positive part. [Barrier construction](Cowling/WeakTransmission.lean) · [Global Green identity](Cowling/WeakMeridian.lean) · [Positive parts](Cowling/WeakPositivePart.lean) · [Density and barrier differences](Cowling/WeakPoloidalDensity.lean)

For each physical field $B$, Lean constructs a unique cylindrical energy jet $u$ whose meridional curl has the same inner product as $B$ against every meridional energy curl. The inverse is bounded and the potential varies continuously with the magnetic field. The two weighted curl components are $-u_1$ and $u_0+u_2$, where the jet consists of the weighted radial derivative, axial derivative and angular term. Their squared physical norm is $2\pi$ times the sum of the three squared jet norms. The global curl relation identifies its Ampère pairing with the original current for every smooth compact profile in squared radius and height, including profiles meeting the axis. For every weak solution, the spatial barrier inequality holds with the positive part of the recovered jet above any real multiple of the barrier. [Cylindrical change of variables and variational potential](Cowling/WeakCylindrical.lean) · [Meridional curl and energy identity](Cowling/WeakMeridionalCurl.lean) · [Ampère identity and solution comparison test](Cowling/WeakPoloidalAmpere.lean)

For every axisymmetric, distributionally solenoidal field in whole-space L², `recovered_curl_eq_full_meridional` identifies the curl of that variational potential with the entire meridional projection. A radial primitive recovers both components for smooth fields. Convolution with radial kernels preserves symmetry and zero divergence and converges in physical L². This proves the identity across the conductor interfaces and in every vacuum component. `solution_full_meridional_recovery` also gives the exact energy decomposition at every nonnegative solution time at which the field is axisymmetric. [Projections and energies](Cowling/WeakMeridionalProjection.lean) · [Radial primitive](Cowling/WeakStreamPrimitive.lean) · [Smooth recovery](Cowling/WeakSmoothRecovery.lean) · [Whole-space smoothing](Cowling/WeakSpatialSmoothing.lean) · [Full identification](Cowling/WeakFieldRecovery.lean)

The positive-part time chain rule holds for the original conductor trajectory recovered from its Cartesian Faraday moments. Smooth squared-radius probes are dense in the weighted conductor space, and their physical sources determine its Bochner derivative on every finite interval. A moving barrier contributes its exact time derivative to the identity. The conductor representative agrees with the restriction of the cylindrical energy potential at every nonnegative time. [Conductor space](Cowling/WeakConductorPivot.lean) · [Unaveraged positive-part test](Cowling/WeakPoloidalTimeEquation.lean)

The original Faraday equation gives a signed toroidal balance for every smooth matching test of the form $(-y\psi,x\psi,0)$. Its circulation is $r^2\psi$. For arbitrary prescribed values on a finite family of distinct bounded off-axis cavities, Lean constructs a single such test and applies the balance on every nonnegative time interval. The conductor pairing and the cavity moments have their physical three-dimensional normalization. The right side contains meridional transport, rotational shear in divergence form and both meridional components of the physical current. Lean proves the distributional radial and axial derivative identities for the toroidal amplitude across all interfaces. [Signed toroidal balance](Cowling/WeakToroidalBalance.lean) · [Construction of simultaneous cavity tests](Cowling/WeakToroidalTraces.lean)

For any axisymmetric field in the physical curl graph, `toroidal_angular_current_bound` proves $\|B_\phi/\rho\|_{L^2(\mathbb R^3)}\leq\|J_z\|_{L^2(\mathbb R^3)}$. A single contraction recovers the angular coefficient from $J_z$ on the entire axisymmetric curl graph. It gives the same estimate in space-time on each finite interval of symmetry. The scalar cutoff lemma bounds the error on a shrinking meridional strip by its angular energy. [Toroidal current and space-time estimate](Cowling/WeakToroidalCurrent.lean) · [Axis cutoff](Cowling/WeakToroidalAxis.lean)

For $A=\rho B_\phi$ and $d\mu=\rho^{-2}dx$, the gradient of the regularized mass with respect to the physical field is $W\Phi_\epsilon'(A)e_\phi/\rho$. Its global curl at an axisymmetric graph pair is $W\Phi_\epsilon''(A)J_m+\nabla W\times(\Phi_\epsilon'(A)e_\phi/\rho)$. The weight and its weak gradient are bounded, the gradient vanishes in vacuum, and the weight may have distinct one-sided normal derivatives. A cavity of circulation $C_j$ and weight $R_j$ contributes test coefficient $R_j\Phi_\epsilon'(C_j)$. [Weighted graph proof](Cowling/WeakWeightedToroidalGraph.lean) · [Frozen-test Faraday identity](Cowling/WeakAllCavityFlux.lean)

For every finite-energy weak solution with axisymmetric initial field, the original regularized mass increment equals the integral of the physical induction power on every nonnegative interval. The conductor mass and the terms $R_j h_j\Phi_\epsilon(C_j)$ for the actual cavities enter both endpoints. Time translation of the test current and electromotive field in $L^2$ proves the chain rule. The same argument gives the total magnetic energy identity for every weak solution. [Time translations](Cowling/WeakTimeCorrelation.lean) · [Unaveraged Faraday identities](Cowling/WeakUnaveragedFaraday.lean) · [All-cavity mass balance](Cowling/WeakToroidalDissipation.lean)

For every physical $L^2(dx)$ weight $W$, `physical_unsigned_mass_current_bound` proves integrability of $W|A|$ in $d\mu$ and bounds the absolute value of its integral by $\|W\|_{L^2(dx)}\|J_z\|_{L^2(dx)}$. A bounded weight on the conductor and finitely many cavities, extended by zero elsewhere, is one such weight. The physical time-square-integral of this mass is controlled by the time integral of the squared current bound on each interval of symmetry. For a bounded nonnegative weight of this class, the regularized mass of the original trajectory converges in time integral to its unsigned mass. [Unsigned mass and space-time estimate](Cowling/WeakPhysicalToroidalMass.lean)

Half of the positive Joule term absorbs transport of the toroidal field. The curvature error tends to zero in the time integral for the original solution. The remaining spatial terms involve rotation and the gradient of the weight. [Interval estimate](Cowling/WeakToroidalRemainder.lean)

For almost every time, write $m=B_m$ and let $g$ be the weak conductor gradient of angular velocity $\Omega$. For each off-axis cavity $D$, choose a smooth cutoff $\chi_D$ that equals one near its closure and vanishes near every other vacuum component. In the physical three-dimensional normalization the sources are

$$
f=m\cdot g,\qquad g_D=-\int_G m\cdot(\Omega\nabla\chi_D+\chi_D g)\,dx .
$$

Lean proves cutoff independence and derives the signed forcing $\int_G\psi f\,dx+\sum_D k_D g_D$ from the original Faraday equation at arbitrary nonnegative endpoints for every smooth matching toroidal test. Here $\psi$ is its circulation and $k_D$ is its constant value in cavity $D$. The spatial estimate $\int_G|f|\,dx+\sum_D|g_D|\le C_G L\|B_m\|_2$ holds under the stated weak coefficient bounds. It also bounds the split source expression with $\psi=W\Phi_\epsilon'(A)$ uniformly in $\epsilon$. The proof for smooth tests uses approximation by interior tests up to the actual conductor boundary. [Projected curl graph](Cowling/WeakProjectedGraph.lean) · [Zero-trace approximation](Cowling/WeakRotationTraces.lean) · [Signed Faraday equation](Cowling/WeakSignedRotation.lean)

The linear variational Dirichlet problem now has an energy solution for arbitrary constant cavity data on every allowed geometry. Lean also solves the problem with prescribed total conormal fluxes and free constant cavity values. With unit bulk source and outward flux $h_D$ equal to each cavity capacity, the scalar profile $q$ and its cavity values are nonnegative. Lean represents $q$ by the physical field $q e_\phi/\rho$ and its global curl. [Dirichlet construction](Cowling/WeakVariationalTorsion.lean) · [Prescribed total fluxes](Cowling/WeakVariationalFlux.lean) · [Positivity](Cowling/WeakTorsionSign.lean)

For unit diffusivity the regularized absolute circulation $\Phi_\epsilon(A)$ itself gives a global graph test. In three-dimensional normalization the variational diffusion pairing with its negative sign equals

$$
-\int_G \Phi_\epsilon(A)\,\frac{dx}{\rho^2}
-\sum_D h_D\Phi_\epsilon(C_D).
$$

This identity holds at every axisymmetric spatial graph pair and almost every time of every weak solution with symmetric initial data. A separate smooth height barrier gives strict bulk damping on every bounded geometry for the allowed coefficient bounds. Its height dependence generally varies along a cavity wall. The general conormal estimate uses the trace of $\eta$ times the conductor-side normal derivative, integrated in $2\pi\,d\ell/\rho$. [Nonlinear diffusion pairing](Cowling/WeakDensityFlux.lean) · [Strict bulk barrier](Cowling/WeakAdjointBarrier.lean) · [Conditional conormal estimate](Cowling/WeakCavityWeightDamping.lean)

`Cowling/WeakEnergy.lean` proves the integrating-factor comparison for **absolutely continuous** energies with **almost-everywhere** differential inequalities. It proves the poloidal absorption estimate, one domination bound in the weak Kato calculation, and `energy_from_component_inequalities`, which derives the field bound on an interval from the two coupled energy inequalities and their source amplitudes.

For arbitrary measurable time dependence, the normalized toroidal torsion problem has a strongly measurable family of solutions. The associated physical field and current have a uniform $L^2$ bound depending only on the geometry and the lower diffusivity bound. Their time translations converge in mean square on every compact interval. At almost every time the profile and the cavity values are nonnegative. Pairing with the regularized absolute circulation gives the prescribed bulk loss and the signed loss $-h_D\Phi_\epsilon(C_D)$ at each toroidal cavity. [Measurable variational construction and signed losses](Cowling/WeakTemporalTorsion.lean)

The normalized elliptic weight can jump in time even when all spatial coefficient derivatives vanish. On every allowed geometry the unit bulk load gives a nonzero profile. For zero velocity and diffusivity switching from 1 to 2 at time 1, uniqueness forces the second profile to be half the first. Alternating between the same values on intervals accumulating at time 1 gives a normalized field with no representative of bounded variation on $[0,2]$. These conclusions hold even if the spatial equation is required only almost everywhere in time. A fixed profile still gives proportional signed losses for scalar time multiples of one diffusivity. [Admissible switching example](Cowling/WeakTorsionJump.lean) · [Fixed spatial profiles](Cowling/WeakWallDiffusion.lean)

For a fixed conductor-side profile with signed outer normal slope $s$ and wall measure $d\mu=2\pi\,d\ell/\rho$, Lean proves

$$
\int \eta s\,d\mu \;\ge\;
\eta_0 \int s\,d\mu -(\eta_1-\eta_0)\int \max(-s,0)\,d\mu .
$$

The lower bound is attained in the class of measurable wall traces between the two ellipticity bounds. This calculation identifies the additional control on the negative slope needed for a time-independent positive flux. [Sharp bound and its extremizer](Cowling/WeakWallDiffusion.lean)

For arbitrary admissible coefficients, an almost-everywhere-in-time ordering in the conductor extends to an ordering of the physical poloidal potential throughout the meridian at every time of the interval, including the endpoints. The proof uses the global Ampère identity on the positive part and continuity of the recovered potential. [Physical current and positive-part test](Cowling/WeakEnergyAmpere.lean) · [Comparison in the vacuum](Cowling/WeakPoloidalBarrierTime.lean)

Lean propagates an ordering from any single starting time for every admissible diffusivity and velocity. If either sign of the recovered potential at time $s$ is bounded in the conductor by $A H$, that sign is bounded by $A e^{-\lambda(t-s)}H$ almost everywhere on the entire meridian for every $t\ge s$. This includes the exterior, all cavities and the initial time itself. The proof restarts the weak equation at $s$, uses the same physical initial field for every approximation, and passes the order to the limit by continuity of the inverse curl. [All-time transmission comparison](Cowling/WeakGeneralPoloidalBarrier.lean)

On every allowed geometry the original interior bounds on angular velocity provide a bounded global axisymmetric Lipschitz extension at almost every time. A local path construction near the smooth wall, interior mollification and a global Lipschitz extension give a bound $C_G L$, also for conductors with cavities. The extended weak gradient has zero azimuthal component. Lean applies this extension to the nonlinear Faraday test, proves the signed conductor and cavity splitting, and bounds the absolute physical rotational power by $W_{\max} C_G L\|B_m\|_2$ uniformly in the regularization scale. [Short paths in the conductor](Cowling/WeakConductorPaths.lean) · [Interior extension](Cowling/WeakInteriorExtension.lean) · [Angular extension and physical power](Cowling/WeakAngularExtension.lean)

Lean proves exponential decay of the total magnetic energy for every existing weak solution with axisymmetric initial field when the meridional speed is at most $\eta_0/(4C_G)$ almost everywhere. The geometry determines $C_G\geq1$. The squared field norm, including the vacuum and all cavities, decays at rate $\eta_0/(2C_G^2)$ with a uniform prefactor multiplying the initial energy. Spatially variable diffusivity may depend measurably on time. The rotation can have any size within the prescribed coefficient bounds. [Small meridional flow theorem](Cowling/WeakMeridionalFlowDecay.lean) · [Geometry and component energy identities](Cowling/WeakComponentEnergy.lean)

A stronger theorem allows large meridional speeds on parts of the evolution. Let $U(t)$ bound the meridional speed throughout the conductor almost everywhere, and suppose $\int_0^t U(r)^2\,dr\le F+\alpha t$ for every $t\geq0$, where $0\leq\alpha<\eta_0^2/C_G^2$. The entire magnetic energy then decays exponentially with rate $\tfrac12(\eta_0/C_G^2-\alpha/\eta_0)$. The allowance $F$ and the bound on differential rotation enter the prefactor. The proof uses a weighted sum of the two physical magnetic energies. [Decay under a time-averaged speed bound](Cowling/WeakMeanFlowDecay.lean)

For unrestricted meridional flow, every $\varepsilon>0$ admits a constant $C_{\varepsilon,G}$ such that the entire toroidal energy satisfies
\[
 \|B_\phi\|_2^2\leq\varepsilon\|J_m\|_2^2+C_{\varepsilon,G}N^2,\qquad
 N=\int W\,|\rho B_\phi|\,d\nu.
\]
Here $J_m$ is the meridional current, $d\nu=\rho^{-2}dx$ is the physical angular measure, and $W$ is any admissible bounded test weight with $W\geq1$. The integral includes the cavity circulation. Lean proves the estimate using the whole-space curl identity, the three-dimensional Sobolev inequality, and approximation in the field and curl norms. The weak equation then gives damping inequalities for both component energies. [Whole-space Sobolev estimate](Cowling/WeakCurlSobolev.lean) · [Approximation and interpolation](Cowling/WeakCurlInterpolation.lean) · [Physical toroidal mass](Cowling/WeakToroidalInterpolation.lean) · [Component damping](Cowling/WeakComponentDamping.lean)

The theorem `weak_decay_of_scalar_observations` proves the stated uniform total-energy bound if the squared conductor norm of the recovered poloidal potential and the squared unsigned toroidal mass obey a common exponential bound beginning at some $s\in[0,1]$. Lean supplies the finite-time energy estimate and finds a graph time $0<s<1$ with current norm controlled by initial magnetic energy. [Initial-time estimates](Cowling/WeakInitialWindow.lean) · [Reduction to the two scalar observations](Cowling/WeakScalarEnergyClosure.lean)

For every allowed flow and every axisymmetric finite-energy weak solution, Lean now bounds the initial amplitude of the poloidal barrier. At a common time $0<s<1$ the recovered potential satisfies $|u(s)|\leq K\|B(0)\|_2 H$ almost everywhere in the conductor, with $K$ independent of the coefficients and the solution for fixed geometry, barrier and coefficient bounds. The proof bounds the fourth moment of the axial field on a radial disk, uses the radial flux formula and passes to the limit in the global field and curl norms. It gives the square-root bound $|u|\leq C_R(\|B\|_2+\|J\|_2)\sqrt{\rho}$ on each fixed ball at every axisymmetric graph pair. [Disk trace](Cowling/WeakMeridianTrace.lean) · [Flux estimate](Cowling/WeakStreamBound.lean) · [Weak initial bound](Cowling/WeakPoloidalStart.lean)

Lean proves uniform exponential decay of the meridional magnetic energy for all coefficients of Theorem 2 and every existing axisymmetric weak solution. The estimate is
\[
  \|B_m(t)\|_{L^2(\mathbb R^3)}^2 \leq K e^{-\sigma t}\|B(0)\|_{L^2(\mathbb R^3)}^2,\qquad t\geq0.
\]
The constants depend only on the geometry and coefficient bounds. The spatial norm includes every cavity and the exterior. Time-grid approximations of an arbitrary measurable diffusivity use admissible spatial profiles with the original ellipticity and spatial derivative bounds. The velocity and initial field are the same throughout the approximation. Strong convergence of the physical weak solutions transfers the estimate. [Time sampling](Cowling/WeakTimeSampling.lean) · [Approximation and meridional decay](Cowling/WeakGeneralMeridionalDecay.lean) · [Convergence of the fields and currents](Cowling/WeakCoefficientLimit.lean)

For the unsigned toroidal circulation $N(t)=\int_{\mathbb R^3}|\rho B_\phi(t)|\,\rho^{-2}dx$, Lean proves
\[
 N(t)-N(s) \le C\int_s^t \|B_m(r)\|_2\,dr
\]
when the currents at the endpoints represent the global distributional curls. The integral defining $N$ includes each cavity circulation. The rotational source on the right has a finite time integral bounded by a constant times $\|B(0)\|_2$. Together with interpolation and the energy identity this proves $\|B(t)\|_2^2\le K\|B(0)\|_2^2$ for every $t\ge0$ under the full coefficient hypotheses. A separate theorem proves the desired exponential decay of total energy as soon as $N(t)^2$ has a uniform exponential bound for almost every $t\ge1$. [Unsigned circulation balance](Cowling/WeakCirculationBalance.lean) · [Reduction to circulation decay](Cowling/WeakToroidalEnergyClosure.lean) · [Uniform total magnetic energy bound](Cowling/WeakUniformMagneticEnergy.lean)

The proof of full energy decay tests the global Faraday law at the circulation scales $h=1,1/2,1/4,\ldots$. Each test includes the conductor and every cavity. Away from the axis the sum of the scaled transport errors is bounded independently of the number of scales. Near the axis the current of each test controls its error. Summing the time identities gives a bound on the integrated diffusion whose linear growth coefficient is independent of the number of tests. [Sum over scales](Cowling/WeakToroidalScales.lean) · [Control near the axis](Cowling/WeakScaleDissipation.lean) · [Time balance](Cowling/WeakScaleTimeBalance.lean)

Interpolation recovers the toroidal energy from each test and an arbitrarily small multiple of the current energy. Averaging these bounds over sufficiently many scales gives arbitrarily small long-time mean total energy, uniformly on the unit ball of initial data. The uniform energy bound after a restart then gives a common time at which the energy has fallen by half. Iteration proves the exponential estimate at every nonnegative time, with constants depending only on the geometry, ellipticity and uniform coefficient bounds. [Interpolation](Cowling/WeakScaleInterpolation.lean) · [Half-life and iteration](Cowling/WeakDecayIteration.lean) · [Theorem 2](Cowling/WeakEnergyTheorem.lean)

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

The classical model encodes the scalar conductor equations, the oriented cavity laws and explicit regularity and far-field hypotheses. Lean identifies the meridional sections of the actual three-dimensional vacuum components, including sections that meet the axis. The relationship between the explicit coefficient and regularity hypotheses and the entire classical class in the manuscript still requires verification. [Classical model](Cowling/Model.lean) · [Physical vacuum geometry](Cowling/ClassicalGeometricVacuum.lean)

A second proof of the classical energy bound starts from differential Maxwell–Faraday on compact smooth tests in physical space and Ohm’s law inside the conductor. Lean shows that a magnetic field with matching one-sided $C^1$ extensions has the required distributional curl and divergence across every wall. It identifies the conductor current with the curl of the classical reconstruction and proves the weak energy bound for its physical integral. Lean constructs the differentiable magnetic trajectory in $L^2$ from finite initial energy, pointwise time differentiation on compact time intervals, and the inverse-cubic exterior decay of the potential’s time derivative. Continuity of the one-sided conductor current up to each wall on compact time intervals gives its local square integrability after extension by zero. Lean now also proves this energy bound directly from classical one-sided electric fields. Their ordinary curls must equal the magnetic time derivative on each open side, their tangential traces must agree, and the chosen vacuum electric field must have an inverse-square bound far from the conductor. The normal electric component may jump on any wall. For a jump with a twice continuously differentiable local extension, Lean constructs a scalar potential vanishing on the wall whose gradient equals the jump there. This proves the global distributional curl identity across the exterior and every cavity. The scalar construction below supplies both electric components under the oriented meridional geometry hypotheses. [Energy from one-sided electric fields](Cowling/ClassicalElectricProfiles.lean) · [Tangential transmission](Cowling/ClassicalWallCurl.lean) · [Normal potential on the walls](Cowling/ClassicalWallGauge.lean) Lean also proves exponential decay of the squared current integrated over each sliding unit time interval. [Energy from the physical profiles](Cowling/ClassicalExterior.lean) · [Energy-space time regularity](Cowling/ClassicalTime.lean) · [Faraday and the current estimate](Cowling/ClassicalFaraday.lean)

For the poloidal magnetic field, the negative electric field has azimuthal component $\rho\,\partial_t w\,e_\phi$. Lean derives this formula from the lifted conductor equation and Ohm's law, including on the rotation axis. Continuity of the angular traces extends their equality to the conductor closure. If $\partial_t w$ has a matched first spatial derivative, the usual far-field bounds and joint second differentiability off the walls imply the global Faraday equation for the poloidal field. The proof constructs its whole-space electric field and identifies its distributional curl with the actual poloidal magnetic time derivative. [Poloidal Faraday proof](Cowling/ClassicalPoloidalFaraday.lean)

Inside the conductor, Lean derives the complete vector Maxwell–Faraday equation from the two scalar evolution equations. The meridional electric field includes compressible advection, differential rotation and variable diffusivity. The proof identifies each curl with its lifted scalar term and then recombines both electric components to give Ohm's law. The Cartesian formulas hold on the axis. For a physical off-axis cavity, Lean also proves that the area integral of the azimuthal magnetic time derivative equals the signed line integral of the positive electric field around the specified oriented boundary curves. It includes both the diffusive and rotational fluxes, allows multiple curves, and proves integrability from the finite-capacity hypothesis. This verifies the scalar compatibility condition. [Cavity circulation and physical flux](Cowling/ClassicalCavityPeriod.lean) [Conductor Faraday equation](Cowling/ClassicalToroidalFaraday.lean) · [Radial derivatives and diffusion](Cowling/ClassicalRadialCalculus.lean)

For a bounded smooth connected off-axis cavity, Lean constructs a square-integrable meridional vacuum electric field at each positive time. Its integral identity gives the magnetic time derivative in the cavity and the signed tangential Ohm trace on every boundary curve for every smooth planar test, including tests with differing values along the wall. The proof derives a Poincaré inequality on the section, constructs a zero-mean curl correction with zero tangential trace, and obtains a smooth lift of the actual conductor wall values from the local spatial regularity of the coefficients and potentials. The curve hypothesis `RepresentsCavityBoundary` specifies orientation and multiplicity by the planar Green identity for smooth one-forms. Deriving this geometric identity from a smooth parametrization remains open. [Physical cavity field](Cowling/ClassicalPhysicalCavity.lean) · [Oriented wall identity](Cowling/ClassicalCavityTrace.lean) · [Curl correction](Cowling/ClassicalCavityElectric.lean) · [Poincaré inequality](Cowling/ClassicalCavityPoincare.lean)

Lean transfers the planar cavity identity to the full three-dimensional cavity, using the cylindrical radius as the volume Jacobian. It constructs a square-integrable electric field and tests its signed Faraday law against every smooth compact Cartesian vector field. The angular boundary integral retains the conductor’s actual electric circulation, and the magnetic term is the time derivative of the actual toroidal field at each physical point. For a bounded signed meridional section crossing the rotation axis, Lean also proves a global curl correction supported in the rotated positive half. The radius factor in the test removes the axis term. Reflection forces the integral of the residual curl to vanish for a symmetric wall lift on a reflection-invariant section. [Physical signed Faraday identity](Cowling/ClassicalRevolvedFaraday.lean) · [Axis test](Cowling/ClassicalAxisCurl.lean) · [Whole-space correction](Cowling/ClassicalVacuumCorrection.lean) · [Reflected section](Cowling/ClassicalReflectedVacuum.lean)

The theorem `classical_decay_from_physical_cavities` derives exponential decay of the whole-space magnetic energy from the scalar equations and the signed circulation laws on the actual conductor. Its hypotheses include admissible coefficients, matching one-sided magnetic fields, finite initial energy, classical regularity on compact time intervals and bounds at infinity on the time derivative of the lifted potential. The cavity curves enumerate the off-axis vacuum components and represent their oriented boundaries in Green's identity. Lean constructs the global variational solution from the classical scalar profiles and identifies its magnetic field and conductor current at every nonnegative time. It also constructs the electric field at every positive time. [Classical decay and the variational solution](Cowling/ClassicalScalarEnergy.lean) · [Whole-space toroidal Faraday law](Cowling/ClassicalToroidalExtension.lean)

For every physical vacuum component meeting the rotation axis, Lean proves that its signed meridional section is connected and smooth across the axis. For the unbounded exterior it proves that cutting this section with a sufficiently large circle preserves connectedness and smoothness and covers any prescribed compact part. The proof also identifies each off-axis cavity with the rotation of its actual positive section. These results supply the entire geometric predicate previously assumed by the classical scalar proof. [Physical vacuum sections](Cowling/ClassicalGeometricVacuum.lean) · [Boundary regularity at the axis](Cowling/ClassicalMeridianBoundary.lean) · [Truncation of the exterior](Cowling/ClassicalVacuumTruncation.lean)

Lean identifies the azimuthal current in the conductor as $-\rho\Delta_5 w$, including its value on the axis. The integral of $|\Delta_5 w|^2$ in the five-dimensional conductor equals $\pi$ times the physical integral of $\rho^2|\Delta_5 w|^2$. The same theorem `classical_decay_from_physical_cavities` bounds the integral of this lifted dissipation over each unit time interval by $C e^{-\sigma t}$ times the initial physical magnetic energy. Axisymmetry carries the required second spatial regularity from the physical section to the entire lifted conductor closure. [Classical current identities](Cowling/ClassicalCurrent.lean) · [Lifted dissipation and physical initial energy](Cowling/ClassicalLiftedVolume.lean)

Lean proves that the distributional Laplacian of the global lifted potential equals the conductor-side Laplacian extended by zero. The proof uses continuity of the first derivative and local one-sided second-order extensions. For a globally matched potential tending to zero at infinity, Lean then proves the pointwise Newton representation on all of five-dimensional space. With $v_5$ the volume of the unit ball, the normalized kernel is $-1/(15v_5|x|^3)$. The proof computes the mass of a regularized kernel, tests the distributional identity at two scales and passes to the limits. The integral is absolutely convergent at every evaluation point, including cavity walls and the axis. [Physical Newton representation](Cowling/ClassicalNewtonRepresentation.lean) Lean also derives the interior parabolic equation for the poloidal current potential by differentiating the scalar induction equation twice in space. The identity uses fourth spatial regularity and local joint third-order regularity of the potential. All derivatives of the coefficients in the resulting equation are spatial. [Distributional source and wall matching](Cowling/ClassicalNewtonSource.lean) · [Interior equation for the poloidal current](Cowling/ClassicalLaplacianEquation.lean)

For classical harmonic extensions, Lean proves the maximum principle on each bounded cavity and on the unbounded exterior with prescribed limiting value. It proves uniqueness, the nonpositive inward-to-vacuum normal derivative for the extension of the constant boundary value one, and the weighted convexity inequality for the three actual Dirichlet data involving the diffusivity and poloidal current. The proof constructs the unit normal and proves that its positive ray enters the vacuum at every smooth conductor wall. For every decaying harmonic extension of the diffusivity with a classical one-sided derivative, Lean proves that its absolute normal derivative is at most $C_G K$ on every wall. The same constant works for all times. The argument uses the spatial $C^2$ bound $K$ on the closed conductor, a local Taylor estimate along interior paths, and explicit vacuum barriers from smooth defining functions. The classical boundary regularity needed to identify those derivatives with variational fluxes remains to be proved. [Vacuum comparison](Cowling/ClassicalVacuumComparison.lean) · [Weighted convexity](Cowling/ClassicalVacuumFlux.lean) · [Physical normal and wall inequality](Cowling/ClassicalPoloidalWall.lean) · [Uniform diffusivity flux bound](Cowling/ClassicalDiffusivityFlux.lean)

For the five-dimensional vacuum Dirichlet problem, Lean constructs a unique finite-energy harmonic extension of each compactly supported $C^1$ lift. The potential belongs to $L^{10/3}$ on the whole space, its distributional gradient belongs to $L^2$, and both agree with the lift on the conductor almost everywhere. Vacuum-supported approximations impose the Dirichlet condition on all walls. The construction applies to the physical diffusivity at each time and to disconnected vacuum regions. The variational flux pairing is symmetric and pairing a datum with itself gives the negative of its exterior gradient energy. A first variation of the minimum energy for unit boundary values proves that nonnegative conductor data have nonpositive total flux. On each bounded vacuum considered separately the total flux is exactly zero. [Energy space](Cowling/ClassicalVacuumEnergySpace.lean) · [Existence and weak gradient](Cowling/ClassicalVacuumDirichlet.lean) · [Green identity](Cowling/ClassicalVacuumGreen.lean) · [Total flux and bounded cavities](Cowling/ClassicalVacuumFluxSign.lean)

For any bounded smooth conductor, Lean constructs a finite positive measure on the entire wall from thin layers inside the conductor. It proves the divergence theorem for this measure, with the same outward normal on overlapping charts and the correct orientation on cavity walls. For a classical vacuum harmonic function with local one-sided $C^2$ extensions at the wall, Lean constructs its continuous normal trace. The integral of this trace against each compact $C^1$ test is the negative of the exterior Dirichlet integral against that test. Lean proves that every decaying classical Dirichlet solution with the same boundary values has the same vacuum gradient almost everywhere as the variational extension. Truncating the difference between the lift and the classical solution supplies tests supported strictly inside the vacuum. Testing harmonicity with them bounds their energies and gives strong convergence of their gradients. This proves equality of the variational pairing and the classical surface integral without assuming a finite Dirichlet integral for the classical solution. [Wall geometry](Cowling/ClassicalWallDefiningFunction.lean) · [Gauss–Green theorem](Cowling/ClassicalGaussGreen.lean) · [Classical exterior flux](Cowling/ClassicalVacuumSurface.lean) · [Interior truncation tests](Cowling/ClassicalVacuumAmplitude.lean) · [Identification of the two fluxes](Cowling/ClassicalVacuumAgreement.lean)

For classical vacuum solutions with local one-sided $C^2$ regularity on the wall, Lean proves that the surface pairing of their actual normal derivatives is symmetric. Its negative on equal data is the finite vacuum Dirichlet energy. Nonnegative conductor data give nonpositive total classical flux. For the regularized poloidal current test $\Phi(z)=(z^2+\varepsilon^2)^{p/2}$, Lean bounds the signed wall term by $C K(p+1)\int_\Gamma \Phi(z)$ for every real $p\ge 2$ and $\varepsilon>0$. Here $K$ bounds the spatial $C^2$ norm of diffusivity. This uses classical harmonic extensions of the three boundary data $\eta$, $\eta z$, and $\eta\Phi(z)$ with that wall regularity. Their existence in this classical class remains a separate step. [Classical surface pairing and weighted estimate](Cowling/ClassicalVacuumWallEnergy.lean)

On the same smooth conductor, Lean proves the quadratic trace inequality with any positive coefficient in front of the bulk gradient energy. It also proves a trace estimate for a scalar and its tangential gradient with one constant for every real exponent $p\ge 2$. These geometric estimates follow from the divergence theorem. [Quadratic trace estimate](Cowling/ClassicalWallTraceInequality.lean) · [Uniform power and tangential trace estimates](Cowling/ClassicalWallPowerTrace.lean)

For the classical poloidal current, Lean derives the differentiated transmission condition on every wall from the induction equation, vacuum harmonicity, and first-derivative matching. The local representatives must be jointly $C^3$ up to each side. If $z=\Delta w_{\mathrm{in}}$ and $n$ points into the vacuum, the jump of the Hessian is $z\,n\otimes n$. The normal derivative of transport therefore picks up precisely $V_n z$. Given a classical harmonic extension $H$ of $\eta z$, the exterior correction $R=w_t+V\cdot\nabla w+2aw-H$ vanishes on each wall. Its derivative into the vacuum is $\eta\partial_n z+(\partial_n\eta-V_n)z-\partial_n H$. Lean also identifies its vacuum Laplacian with the negative of the spatial forcing expression in the conductor equation, evaluated using the vacuum potential and extended coefficients. A separate Green identity pairs the flux of a compact scalar minus its harmonic extension with volume forcing over every vacuum component. [Hessian jump](Cowling/ClassicalWallHessian.lean) · [Transmission from the physical equations](Cowling/ClassicalCurrentTransmission.lean) · [Vacuum correction](Cowling/ClassicalVacuumCurrent.lean) · [Green identity](Cowling/ClassicalVacuumPoissonPair.lean)

For any fixed compact set $K$, Lean proves $\int_{K\cap D}|H|^q\le C_{G,K}\int_{\partial G}|b|^q$ for every classical harmonic extension $H$ of wall data $b$ and every real $q\ge1$. Here $D$ is the union of the vacuum components of the nonempty lifted conductor. One constant works for all data and exponents. The proof constructs a compact smooth test with constant wall value and positive Laplacian on $K\cap\overline D$. Convex truncation handles zeros of $H$ and the unbounded exterior. Hölder's inequality and the exterior Green identity then bound the surface pairing of $\partial_n F-SF$ for a compact smooth scalar $F$ by its vacuum volume source and the boundary norm of the test datum, whenever its classical harmonic extension exists. [Construction of the geometric test](Cowling/ClassicalVacuumPoissonMass.lean) · [Power integral and normal forcing estimates](Cowling/ClassicalVacuumPowerMass.lean)

For the actual poloidal boundary forcing $g=\eta\partial_n z+(\partial_n\eta-V_n)z-S(\eta z)$, Lean further proves $\|g\|_{L^p(\partial G)}\le C\|f_{\rm ext}\|_{L^p(K\cap D)}$ for every real $p\ge2$. The cutoff defining $K$ and the constant are independent of $p$ and time. The volume source $f_{\rm ext}$ is evaluated explicitly from the vacuum potential and the cutoff velocity and reaction, using only spatial derivatives. The proof constructs the compact representative, proves harmonicity of the physical time derivative and uses the interface equation to identify the flux. It assumes regular classical harmonic extensions for smooth auxiliary wall data and for $\eta z$, together with local smoothness and decay of $w_t$ in the vacuum. [Smooth-test duality](Cowling/ClassicalBoundaryForcing.lean) · [Identification of the physical forcing](Cowling/ClassicalPhysicalBoundaryForcing.lean) · [Volume forcing estimate](Cowling/ClassicalTransportRepresentative.lean)

Lean constructs one compactly supported spatial extension for every coefficient on a fixed bounded smooth conductor. An interior bound $k$ on values and Cartesian derivatives through order two gives a global bound $C_G k$, uniformly in time. The construction uses three interior sampling points and matches the value, differential and full Hessian on every wall. [Conductor extension](Cowling/ClassicalUniformExtension.lean)

Let $J_2(w)$ be the sum of the absolute values of $w$, its first spatial derivatives and its second spatial derivatives. Lean proves that the conductor volume forcing satisfies $\|F\|_{L^p(G)}\le 21k\|J_2(w_{\rm in})\|_{L^p(G)}$. For the wall forcing it proves $\|g\|_{L^p(\partial G)}\le Ck\|J_2(w_{\rm vac})\|_{L^p(K\cap D)}$ for every real $p\ge2$, with the same compact set and constant at every positive time. Here $k$ bounds the coefficients only on the closed conductor. Replacing the exterior coefficients preserves the interior equation and the physical velocity on the wall. The right-hand norms are finite under the stated local smoothness assumptions. Lean also derives the pointwise Newton formula for all five first derivatives. Its derivative kernel has an integrable pole of order four. Integrating by parts against the expanding shell eliminates the far-field term using boundedness of the potential. For each fixed compact set in the lift, one constant bounds the local $L^p$ norm of the potential and its gradient by the conductor $L^p$ norm of the current $z$, simultaneously for all real $p>1$ and all solution times. The compact set may cross interfaces and include cavities. Lean also proves the exact square-integral identity $\int_{\mathbb R^5}|D^2w|_{\mathrm F}^2=\int_{G_5}|z|^2$, where the left side sums all 25 squared Cartesian Hessian entries. Compact cutoffs, integration by parts on the matched gradient and the far-field limit account for every vacuum component. In particular, the $L^2$ norms of the actual conductor and wall forcing are together bounded by $Ck\|z\|_{L^2(G_5)}$ under the classical harmonic-extension hypotheses above. The Hessian estimate with controlled growth for $p>2$ remains open in Lean. [Hessian identity](Cowling/ClassicalHessianGlobal.lean) · [Second-order power estimate](Cowling/ClassicalNewtonSecondEstimate.lean) · [Conductor and wall forcing](Cowling/ClassicalSquareForcing.lean) · [First-order power estimate](Cowling/ClassicalNewtonLowerEstimate.lean) · [Gradient representation](Cowling/ClassicalNewtonGradient.lean) [Physical forcing estimates](Cowling/ClassicalWallPotentialEstimate.lean)

For the classical poloidal pointwise estimate, Lean proves that the manuscript’s finite-exponent estimate on shrinking cylinders gives a bound up to the conductor wall and final time. The proof handles the full sequence of exponents, the uniform product of constants, the limit to a pointwise bound, and removal of the positive regularization. It converts the unit-window energy rate to a pointwise rate half as large. The hypothesis `MoserStepOn` still requires a proof from the poloidal differential equation and its exterior boundary condition. [Moser iteration and endpoint estimate](Cowling/ClassicalMoser.lean)

## Analytic proofs that remain for the classical theorem

The following steps in the manuscript’s classical proof remain to be formalized for Theorem 1.

1. The transmission maximum principle and scalar barrier estimate must be proved.
2. The direct scalar energy argument still requires its interface identities and its limits at infinity and on the axis. The Maxwell argument gives whole-space energy decay on the physical geometry with oriented cavity curves. A comparison of its explicit coefficient and regularity assumptions with the full manuscript class remains open.
3. The restricted Sobolev inequality and interpolation estimate must be connected
   to the actual lifted energy integrals.
4. The adjoint weight must be constructed, and its boundary and axis properties
   must be proved.
5. The Kato inequality, cavity flux cancellation and weighted-mass decay must be
   proved from the coupled conductor and Faraday equations.
6. The parabolic window-smoothing bound must be proved. The current
   `window_smoothing` field is an explicit assumption.
7. The existence of classical auxiliary Dirichlet solutions regular up to every wall, the forcing estimates in terms of the conductor current for exponents above two, and the finite-exponent bound for the Moser iteration must be derived under the manuscript hypotheses.
8. The toroidal parabolic boundary regularity estimate must be proved.
9. The complete geometry and regularity hypotheses must be stated and connected
   to these estimates without adding unjustified assumptions.

In particular, `EnergyAnalyticEstimates.mass_decay` assumes weighted-mass decay.
The project does not derive it from the Kato inequality. Similarly,
`strong_conclusion_of_uniform_estimates` only puts already supplied bounds on the
full field and full current under common constants. It is not the missing
regularity proof.

No local declaration uses `axiom`, `sorry` or `admit` to fill these gaps. The gaps
remain explicit hypotheses or unproved target propositions for Theorem 1. The
separate finite-energy Theorem 2 has a proof from its geometry and coefficient
hypotheses.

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
