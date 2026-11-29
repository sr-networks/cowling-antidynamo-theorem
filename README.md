# Cowling’s axisymmetric antidynamo theorem

**Lean 4 verified (2,062 audited theorems, zero `sorry`, standard axioms only).** This repository documents a research note and Lean 4 formalization developed with GPT Astra 6.2. Lean verifies both **Theorem 1** (classical energy decay from time zero and uniform pointwise decay of the magnetic field and conductor current) and **Theorem 2** (existence, uniqueness, uniform exponential energy decay, and signed cavity balances for every finite-energy weak solution) under their respective hypotheses. Both the manuscript and formal statements await independent peer review. [Classical theorem](outputs/cowling-lean/Cowling/ClassicalPhysicalTheoremOne.lean) · [Weak theorem](outputs/cowling-lean/Cowling/WeakPhysicalTheoremTwo.lean) · [Verification record](outputs/cowling-lean/verification.json)

[Read the paper (PDF)](outputs/cowling-energy-proof.pdf) · [LaTeX source](outputs/cowling-energy-proof.tex) · [Lean project](outputs/cowling-lean/) · [Download the Lean sources (ZIP)](outputs/cowling-lean.zip)

![Axisymmetric magnetic field around a gas-giant planet](assets/axisymmetric-magnetic-field.jpg)
*Conceptual illustration of an axisymmetric planetary magnetic field: perfectly rotationally symmetric dipole field loops (cyan) around a gas-giant planet’s spin axis. Cowling’s theorem proves that a perfectly symmetric magnetic field like this cannot sustain itself by fluid motion alone.*

## The claim in plain language

Inside planets like Earth and stars like the Sun, spinning, churning, electrically conducting fluids generate magnetic fields. Fluid motion stretches, twists, and compresses magnetic field lines, while electrical resistance tries to smooth them out and make them fade away. A **dynamo** is a fluid motion that keeps regenerating the magnetic field indefinitely instead of letting it die.

Now imagine the entire system is **perfectly symmetric around a north–south axis** — like an object turned on a lathe — so that the container, the fluid flow, the electrical conductivity, and the magnetic field look identical from every longitude around the axis.

This paper proves that even if you allow almost every physical complication once proposed as a possible loophole —

- a **compressible** fluid that expands and contracts rather than flowing like incompressible water,
- **electrical conductivity** that varies from place to place and changes over time,
- **rapidly or irregularly time-varying** fluid motions (without assuming smooth time variation), and
- **hollow, donut-shaped insulating cavities** enclosed inside the conductor —

a perfectly axisymmetric magnetic field **still cannot sustain itself**. Its total magnetic energy decays exponentially to zero, and under mild spatial smoothness bounds the magnetic field everywhere in space and the electric current everywhere in the conductor fade away uniformly — they cannot survive even by hiding in intense localized spikes along the rotation axis or at the conductor boundary.

## Why symmetry had to fail: Einstein, hidden fields, and Saturn

Cowling’s theorem sits at the center of one of the great plot twists in planetary and stellar physics. From the outside, cosmic magnetic fields often look remarkably symmetric around a planet’s or star’s spin axis. Earth’s magnetic dipole is only modestly tilted, and **Saturn’s external magnetic field** — first glimpsed by Pioneer and Voyager and pinned down by Cassini’s Grand Finale orbits (Dougherty et al. 2018) — is aligned with its rotation axis to within less than $0.007^\circ$, making it astonishingly close to axisymmetric.

When **Thomas Cowling** (1934) proved that a steady, perfectly axisymmetric magnetic field cannot be maintained by fluid dynamo action, many physicists took it as a fatal blow to fluid dynamo theory itself. In the late 1930s, when geophysicist **Walter Elsasser** — now regarded as a founder of modern geodynamo theory — explained his fluid-dynamo program and Cowling’s theorem to **Albert Einstein**, Einstein’s famous instinct for symmetry and simplicity rebelled against the idea that nature would have to break rotational symmetry just to produce an almost symmetric planetary dipole. As later recounted by Paul H. Roberts and recorded by Fritz Krause (1993), Einstein replied:

> *“If such simple solutions are impossible, self-excited fluid dynamos cannot exist.”*

For once, Einstein’s intuition misled him. Nature *does* break axisymmetry inside planets and stars — three-dimensional, non-axisymmetric fluid motions and magnetic fields are mandatory to keep a dynamo alive. The reason we often **do not see** those non-axisymmetric magnetic fields from outside is that they are hidden deep in the interior: higher-order asymmetric components fall off more steeply with distance from the core, and in Saturn’s case, a stably stratified, differentially rotating conducting layer above the dynamo region (Stevenson 1980, 1982) acts as an electromagnetic skin-effect filter that screens out the non-axisymmetric field components generated below, letting only the nearly axisymmetric field emerge into space.

## Main results of the paper

The research note studies a fixed, bounded, connected, smooth axisymmetric conductor $G_3 \subset \mathbb{R}^3$ with scalar positive magnetic diffusivity $0 < \eta_0 \le \eta \le \eta_1 < \infty$, constant magnetic permeability, a time-dependent compressible axisymmetric flow $v$, and a current-free vacuum complement (including finitely many enclosed off-axis toroidal cavities, each governed by global Faraday’s law) with no imposed field at infinity.

**Theorem 1 (Classical solutions, Sections 1–7).** Every smooth classical axisymmetric solution of finite initial magnetic energy satisfies exponential decay of total magnetic energy,

```math
\int_{\mathbb{R}^3} |B(x,t)|^2\,\mathrm{d}x \le C e^{-\sigma t} \qquad (t \ge 0).
```

If, additionally, the five-dimensional lifted coefficients $(\eta, V, a)$ satisfy uniform spatial $C^2$ bounds (with **no** uniform bounds on coefficient time derivatives), then both the magnetic field everywhere in $\mathbb{R}^3$ and the electric current in the conductor decay uniformly and exponentially in $L^\infty$:

```math
\|B(t)\|_{L^\infty(\mathbb{R}^3)} + \|\mathrm{curl}\, B(t)\|_{L^\infty(G_3)} \le C e^{-\sigma t}.
```

**Theorem 2 (Finite-energy weak solutions, Section 8).** Under measurable time dependence and uniform spatial bounds on $\eta$, $\nabla_x\eta$, $a = v_\rho/\rho$, $v_z$, and $\Omega = v_\phi/\rho$ (with $\Omega \in L^\infty_t W^{1,\infty}_x(G_3)$, requiring neither $`\mathrm{div}_3 v`$ nor $`\eta_\rho/\rho`$ bounds), every axisymmetric initial field $B_0 \in L^2(\mathbb{R}^3)^3$ that is globally divergence-free and curl-free in open vacuum (including fields with initial interface jumps / surface currents) admits a **unique** finite-energy weak solution of the global Faraday law. It satisfies the uniform exponential energy bound

```math
\|B(t)\|_{L^2(\mathbb{R}^3)}^2 \le K e^{-\sigma t} \|B_0\|_{L^2(\mathbb{R}^3)}^2 \qquad (t \ge 0),
```

with $K < \infty$ and $\sigma > 0$ depending only on the geometry, ellipticity, and the stated uniform coefficient bounds. The norm includes the conductor, the unbounded exterior vacuum, and every enclosed cavity.

**Three-dimensional coefficients under exact field symmetry (Section 8).** If a weak solution $B$ remains axisymmetric at every time, averaging the global Faraday law over rotations about the symmetry axis shows that $B$ solves the same problem for the rotationally averaged coefficients, so Theorem 2 applies whenever those averages satisfy its bounds.

The note does not claim universal decay rates independent of the flow amplitude or geometry, and it is a research draft awaiting independent peer review.

## Comparison to previous research

Cowling’s original 1934 proof treated steady, incompressible flows with constant resistivity. Over the following decades the argument was progressively extended — to stationary compressible fields with variable $\eta$ (Backus & Chandrasekhar 1956; Lortz 1968), time-dependent incompressible energy bounds (Backus 1957), exponential decay of the meridional scalar potential in compressible time-dependent flows (Hide & Palmer 1982; Lortz & Meyer-Spasche 1982; Ivers & James 1984), and a planar model of azimuthal decay using positive auxiliary weights (Lortz, Meyer-Spasche & Stredulinsky 1984).

A major synthesis was presented by **Kaiser and Tilgner** (*The axisymmetric antidynamo theorem revisited*, `arXiv:1210.7122v2`, July 2013; published in *SIAM J. Appl. Math.* 74(2), pp. 571–597, 2014). Auditing both the July 2013 arXiv preprint and the published 2014 journal article reveals the following:

1. **Failure of the evolving positive-weight lemma (KT14 Theorem 2 & Appendix A — unfixed in SIAM 2014 and reused in Kaiser 2018):** In both `arXiv:1210.7122v2` and the published 2014 journal version (pp. 582–584 and Appendix A, pp. 592–593), Kaiser and Tilgner’s azimuthal decay proof relies on a positive solution $P(x,t)$ of an auxiliary Neumann problem claimed to satisfy time-independent bounds $0 < \underline{P} \le P(\cdot, t) \le \overline{P}$ for all $t \ge 0$. That theorem is false as stated: on the unit ball $`B_1(0)`$ with $v = 0$, $`\eta = \eta_0 + \alpha\rho^2`$, and $P(\cdot,0) = 1$, the exact five-dimensional solution is $P(x,t) = e^{4\alpha t}$, which grows without bound for $\alpha > 0$ (and decays to zero for $`-\eta_0 < \alpha < 0`$). Even with constant diffusivity $`\eta \equiv \eta_0`$ and smooth compressible flow $v(x) = \pm(1 - r^2)x$, the five-dimensional integral of $P$ cannot remain uniformly bounded above and away from zero. The oversight in Appendix A (p. 593) is the claim that the governing PDE from Lortz et al. (1984) enters the proof only twice; in fact it enters a third time via total mass conservation, which is broken by the five-dimensional reaction term $`c = -2(\partial_\rho\eta/\rho + v_\rho/\rho)`$.
   - *Propagation to Kaiser (2018):* In *Approximately Axisymmetric Antidynamo Theorems* (*SIAM J. Appl. Math.* 78(6), 3188–3212, 2018), the weakly compressible Theorems 1–2 do not use evolving weights, but the general fully compressible/variable-diffusivity result (**Theorem 3**, Section 6) imports KT14 Theorem 2 directly as **Lemma 1** (p. 3206) and repeats the same invalid argument in **Lemma 2** (pp. 3206, 3212) for a backward meridional auxiliary weight $Q(x,t)$, which likewise blows up exponentially for smooth inward radial flows on $`B_1(0)`$ (e.g. $v(x) = -20(1 - r^2)x$ with constant diffusivity).
   - *Fix in this note:* Sections 5 and 8 avoid evolving Neumann weights entirely, using a **time-independent** weight $W(\rho,z)$ built once from two stationary quasilinear elliptic equations, coupled with Kato’s inequality and either Aronson Gaussian bounds / Dong–Kim $L^p$ regularity (Theorem 1) or a direct 3D $L^1$ to $L^6$ Sobolev interpolation (Theorem 2).
2. **Enclosed toroidal vacuum cavities (missing in arXiv v2; excluded by assumption in SIAM 2014):** In `arXiv:1210.7122v2`, vacuum curl-freeness and decay at infinity were used to set $`A = \rho B_\phi = 0`$ on every vacuum component without restricting the vacuum topology; for a conductor enclosing an off-axis toroidal cavity, the printed magnetic-only equations admit nonzero stationary toroidal fields (e.g., in a ball with an enclosed solid torus removed, constant $\eta$, and $v = 0$). In the published 2014 SIAM version (p. 574), Kaiser and Tilgner added the explicit hypothesis that both $G$ and its vacuum complement $\widehat{G} = \mathbb{R}^3 \setminus \overline{G}$ are connected, which makes $A = 0$ valid by excluding enclosed cavities altogether.
   - *Generalization in this note:* Rather than restricting to a connected vacuum, this note treats arbitrary finite families of enclosed off-axis toroidal cavities by tracking each cavity’s dynamic flux amplitude $`C_j(t)`$ through the physically required global Faraday circulation equation, built directly into both the classical adjoint weight and the weak Faraday test space $\mathcal{V}$.
3. **Self-contained regularity, weak solutions, and weaker hypotheses:** Instead of appealing to an external $C^4$ higher-order decay theorem for poloidal field and current decay, Section 4 gives a self-contained boundary-cancellation identity and feedback Moser iteration under uniform spatial $C^2$ bounds without requiring $`\mathbf{n}\cdot\mathbf{v}|_{\partial G} = 0`$ or uniform time-derivative bounds. Section 8 removes the smooth-solution assumption altogether by proving existence, uniqueness, and energy decay directly in the global Faraday energy class.

Section 9 of the manuscript now compares the July 2013 preprint with the published 2014 paper, gives the counterexample to its auxiliary-weight bound, and identifies where the 2018 proof uses the same bound. Kaiser and Tilgner treat quantitative decay-rate asymptotics separately in Sections 5 and 6 of their 2014 article. [Manuscript](outputs/cowling-energy-proof.pdf) · [2014 SIAM article](https://doi.org/10.1137/130928376) · [2018 SIAM article](https://doi.org/10.1137/18M1173174)

## Broader implications for dynamo theory

- **Closing classical loopholes rigorously:** After Voyager discovered Saturn’s near-axisymmetric field, compressibility and time dependence were seriously proposed as possible escape routes from Cowling’s theorem (e.g. Todoeschuck & Rochester 1980). Together, Theorems 1 and 2 show rigorously — even for rough time-dependent flows, variable scalar resistivity, weak solutions with initial surface currents, and conductors containing insulating cavities — that no such loophole exists.
- **No hidden singular flux concentration:** Proving uniform ($L^\infty$) decay of both $B$ and $`\mathrm{curl}\, B`$ rules out the mathematical possibility that energy decays while magnetic flux or current concentrates into intense filaments along the axis or boundary layers at the conductor surface.
- **Physical boundary modeling in complex topologies:** The cavity counterexample underscores that magnetic-only matching is underdetermined whenever a conductor encloses an off-axis insulating void; global Faraday circulation is essential in layered or multiply connected MHD geometries.
- **Mandatory 3D symmetry breaking vs. slow decay at high $R_m$:** Every self-sustaining planetary, stellar, or laboratory dynamo with scalar resistivity must genuinely break axisymmetry in three dimensions. At the same time, exponential decay at *some* rate $\sigma > 0$ does not mean *fast* decay: at the huge magnetic Reynolds numbers $R_m$ of stars and planetary cores, axisymmetric flows can still slow ohmic decay drastically or cause strong transient amplification, even though permanent maintenance is impossible.
- **Mapping the true frontier:** By sealing the exact axisymmetric scalar-resistivity case at full weak-solution generality, the result sharpens where active dynamo theory and open antidynamo questions live: quantitative *approximately axisymmetric* bounds (how small can the non-axisymmetric component be?), non-scalar/anisotropic transport effects (such as Hall drift or ambipolar diffusion), and the full nonlinear coupling to the fluid momentum equations.

## Lean verification

**Lean proves both Theorem 1 and Theorem 2** (2,062 audited theorems, zero `sorry`, standard axioms `Classical.choice`, `Quot.sound`, and `propext` only).

- **Theorem 1 (classical solutions):** Lean proves exponential magnetic-energy decay from $t = 0$ and uniform pointwise exponential decay of both the magnetic field and the conductor current (from $t \ge 2$, extending to $t \ge 0$ for compatible smooth initial data). [Classical theorem](outputs/cowling-lean/Cowling/ClassicalPhysicalTheoremOne.lean)
- **Theorem 2 (finite-energy weak solutions):** For every compatible axisymmetric initial field, Lean proves existence, uniqueness, signed cavity balances, and the uniform exponential energy bound above — with constants depending only on geometry, ellipticity, and the uniform coefficient bounds, covering the conductor, the unbounded vacuum, and every enclosed cavity. [Weak theorem](outputs/cowling-lean/Cowling/WeakPhysicalTheoremTwo.lean) · [Weak energy theorem](outputs/cowling-lean/Cowling/WeakEnergyTheorem.lean) · [Formal statement and hypotheses](outputs/cowling-lean/Cowling/Weak.lean) · [Verification record](outputs/cowling-lean/verification.json)

Lean constructs a global test field for each bounded vacuum cavity separated from the axis. For every finite-energy weak solution, it proves the integrated balance between the change in the cavity moment, conductor storage and electromotive forcing. It also bounds the sum of the projected cavity energies by the total magnetic energy. [Cavity proofs](outputs/cowling-lean/Cowling/WeakCavity.lean)

For any axisymmetric, distributionally divergence-free field in $L^2(\mathbb R^3)$, Lean proves that the curl of its recovered poloidal potential is its **entire meridional field**. The equality holds in the conductor, exterior vacuum and enclosed cavities together. For an admissible weak solution, symmetry of the initial field propagates to every nonnegative time. [Full recovery](outputs/cowling-lean/Cowling/WeakFieldRecovery.lean) · [Propagation of symmetry](outputs/cowling-lean/Cowling/WeakSolutionSymmetry.lean)

For every coefficient family allowed by Theorem 2, an initial ordering of the poloidal potential in the conductor propagates across all interfaces at every subsequent time. The meridional magnetic energy decays exponentially throughout the conductor, the exterior and the cavities, with constants depending only on the geometry and coefficient bounds. [All-time comparison](outputs/cowling-lean/Cowling/WeakGeneralPoloidalBarrier.lean) · [Meridional decay](outputs/cowling-lean/Cowling/WeakGeneralMeridionalDecay.lean)

Lean proves that the toroidal circulation $A=\rho B_\phi$ is constant in each connected vacuum component at every rotation-symmetric solution time. It vanishes in the exterior and in every component meeting the axis. In a bounded off-axis cavity its value is the physical cavity moment divided by the capacity. Faraday’s law tracks that moment together with conductor storage. [Vacuum and cavity modes](outputs/cowling-lean/Cowling/WeakVacuumCirculation.lean) · [Signed cavity balance](outputs/cowling-lean/Cowling/WeakToroidalTraces.lean)

For every finite-energy weak solution with axisymmetric initial field, the weighted nonlinear toroidal test is admissible in space and time. On every nonnegative interval Lean proves the change in regularized mass equals the integrated physical Faraday power. Each bounded off-axis cavity contributes its own capacity times the change in its weighted mass. The exterior and cavities meeting the axis contribute zero. The estimate retains the nonnegative meridional Joule term. [Admissibility](outputs/cowling-lean/Cowling/WeakWeightedToroidalGraph.lean) · [Mass balance with all cavities](outputs/cowling-lean/Cowling/WeakToroidalDissipation.lean) · [Joule estimate](outputs/cowling-lean/Cowling/WeakToroidalJoule.lean)

Every finite-energy weak solution also satisfies the exact total magnetic energy identity at arbitrary nonnegative endpoints. Two weak solutions with the same initial field have the same magnetic field at every nonnegative time and the same current almost everywhere. Both results allow general initial fields. [Magnetic energy identity](outputs/cowling-lean/Cowling/WeakUnaveragedFaraday.lean) · [Uniqueness](outputs/cowling-lean/Cowling/WeakUniqueness.lean)

For general admissible diffusivity, Lean constructs a strongly measurable family of nonnegative toroidal profiles. The associated field and current have uniformly bounded $L^2$ norms, and their time translations converge in mean square on compact intervals. At almost every time the diffusion identity gives the signed loss $-h_D\Phi_\epsilon(C_D)$ for every toroidal cavity. The normalized profile can jump. When spatially uniform diffusivity changes from 1 to 2, its defining equation forces the nonzero profile to halve. Repeated switches between the same two admissible values can force infinite total variation on a finite interval for every representative, even if the defining equation is imposed only almost everywhere in time. [Measurable weights and signed losses](outputs/cowling-lean/Cowling/WeakTemporalTorsion.lean) · [Jump example](outputs/cowling-lean/Cowling/WeakTorsionJump.lean)

The interior angular-velocity hypotheses give a bounded axisymmetric Lipschitz extension on every allowed conductor for almost every time, with a bound uniform in time. The nonlinear rotational power therefore splits into its conductor contribution and each signed cavity contribution. Its absolute value is bounded by $C_G L\|B_m\|_2$ times the test-weight bound, uniformly in the regularization parameter. [Extension from the interior and physical power estimate](outputs/cowling-lean/Cowling/WeakAngularExtension.lean) · [Signed cavity flux](outputs/cowling-lean/Cowling/WeakRotationExtension.lean)

For a fixed profile with outward normal slope $s$, the signed wall estimate subtracts $(\eta_1-\eta_0)\int s_-$ from $\eta_0\int s$, where $s_-=\max(-s,0)$ and both integrals use the physical wall measure. This lower bound is sharp over measurable wall traces between the ellipticity bounds. [Sharp signed-slope bound](outputs/cowling-lean/Cowling/WeakWallDiffusion.lean) · [Bulk barrier](outputs/cowling-lean/Cowling/WeakAdjointBarrier.lean)

Lean proves exponential decay of the total magnetic energy for every existing solution with axisymmetric initial field when the meridional speed is at most $\eta_0/(4C_G)$ almost everywhere. The constant $C_G$ depends only on geometry. The result allows the full time dependence of the diffusivity, every allowed vacuum cavity, and differential rotation of any size within the prescribed bounds. [Small meridional flow theorem](outputs/cowling-lean/Cowling/WeakMeridionalFlowDecay.lean)

The same conclusion also holds when the meridional velocity has large bursts. If $U(t)$ bounds its spatial magnitude and $\int_0^t U(r)^2\,dr\leq F+\alpha t$ for all $t\geq0$ with $0\leq\alpha<\eta_0^2/C_G^2$, Lean proves exponential decay with a rate independent of the finite allowance $F$. [Decay under a time-averaged speed bound](outputs/cowling-lean/Cowling/WeakMeanFlowDecay.lean)

For arbitrary allowed flow, the Lean proof sums the physical Faraday balances at successively halved circulation scales. The summed transport error away from the axis stays bounded as the number of tests increases. Near the axis, diffusion controls that error. Averaging the estimates over the scales makes the long-time mean of the total magnetic energy uniformly small for initial fields with norm at most one. Restarting the evolution gives a common time in which the energy falls by half, and iteration gives exponential decay. [Summed time balance](outputs/cowling-lean/Cowling/WeakScaleTimeBalance.lean) · [Energy interpolation](outputs/cowling-lean/Cowling/WeakScaleInterpolation.lean) · [Exponential decay by iteration](outputs/cowling-lean/Cowling/WeakDecayIteration.lean)

Lean proves the full existence and uniqueness statement for every compatible initial field, including initial jumps at conductor and cavity walls. The magnetic graph density proof uses a smooth deformation of all the interfaces and a norm-convergent approximation of the physical field. The project pins Lean 4.35.0 and mathlib. [Existence and uniqueness](outputs/cowling-lean/Cowling/WeakInitialApproximation.lean) · [Formalization guide](outputs/cowling-lean/README.md) · [Verification record](outputs/cowling-lean/verification.json)

With Lean managed by Elan and Python 3 installed, run the verification from the repository root.

```sh
cd outputs/cowling-lean
python3 check.py
```

## Building the paper

The manuscript is a single LaTeX file with its bibliography included. To regenerate the PDF from the repository root, use a TeX installation with `latexmk` and pdfLaTeX.

```sh
cd outputs
latexmk -pdf -interaction=nonstopmode -halt-on-error cowling-energy-proof.tex
```

## Working material and references

The working directory contains earlier proof drafts, development checks, and bibliographic records: [Working materials](work/README.md).

### Historical context & planetary magnetism
- **T. O. Cowling (1934)**, *The magnetic field of sunspots*, *Mon. Not. R. Astron. Soc.* 94, 39–48.
- **F. Krause (1993)**, *The Cosmic Dynamo: From t = −∞ to Cowling’s Theorem: A Review on History*, in *The Cosmic Dynamo*, IAU Symposium Vol. 157, Kluwer Academic Publishers, pp. 487–499 (records Paul H. Roberts’s account of Walter Elsasser’s conversation with Albert Einstein). https://doi.org/10.1017/S0074180900174650
- **D. J. Stevenson (1980)**, *Saturn’s luminosity and magnetism*, *Science* 208(4445), 746–748. https://doi.org/10.1126/science.208.4445.746
- **D. J. Stevenson (1982)**, *Reducing the non-axisymmetry of a planetary dynamo and an application to Saturn*, *Geophys. Astrophys. Fluid Dynam.* 21(1–2), 113–127. https://doi.org/10.1080/03091928208209008
- **M. K. Dougherty et al. (2018)**, *Saturn’s magnetic field revealed by the Cassini Grand Finale*, *Science* 362(6410), aat5434. https://doi.org/10.1126/science.aat5434

### Antidynamo literature
- **G. E. Backus & S. Chandrasekhar (1956)**, *On Cowling’s theorem on the impossibility of self-maintained axisymmetric homogeneous dynamos*, *Proc. Natl. Acad. Sci. USA* 42, 105–109.
- **G. Backus (1957)**, *The axisymmetric self-excited fluid dynamo*, *Astrophys. J.* 125, 500–524.
- **D. Lortz (1968)**, *Impossibility of steady dynamos with certain symmetries*, *Phys. Fluids* 11, 913–916.
- **J. Todoeschuck & M. G. Rochester (1980)**, *The effect of compressible flow on antidynamo theorems*, *Nature* 284, 250–251.
- **R. Hide & T. N. Palmer (1982)**, *Generalization of Cowling’s theorem*, *Geophys. Astrophys. Fluid Dynam.* 19, 301–309.
- **D. Lortz & R. Meyer-Spasche (1982)**, *On the decay of symmetric dynamo fields*, *Math. Methods Appl. Sci.* 4, 91–97; *On the decay of symmetric toroidal dynamo fields*, *Z. Naturforsch.* 37a, 736–740.
- **D. J. Ivers & R. W. James (1984)**, *Axisymmetric antidynamo theorems in compressible nonuniform conducting fluids*, *Philos. Trans. R. Soc. Lond. A* 312, 179–218.
- **D. Lortz, R. Meyer-Spasche & E. W. Stredulinsky (1984)**, *Asymptotic behavior of the solutions of certain parabolic equations*, *Comm. Pure Appl. Math.* 37, 677–703.
- **E. W. Stredulinsky, R. Meyer-Spasche & D. Lortz (1986)**, *Asymptotic behavior of solutions of certain parabolic problems with space and time dependent coefficients*, *Comm. Pure Appl. Math.* 39, 233–266.
- **R. Kaiser & A. Tilgner (2014)**, *The axisymmetric antidynamo theorem revisited*, *SIAM J. Appl. Math.* 74(2), 571–597. https://doi.org/10.1137/130928376 · Preprint (`arXiv:1210.7122v2`, July 2013): https://arxiv.org/abs/1210.7122
- **R. Kaiser (2018)**, *Approximately axisymmetric antidynamo theorems*, *SIAM J. Appl. Math.* 78(6), 3188–3212. https://doi.org/10.1137/18M1173174

### PDE and analytic tools used in the proof
- **D. G. Aronson (1968)**, *Non-negative solutions of linear parabolic equations*, *Ann. Scuola Norm. Sup. Pisa* 22, 607–694. https://www.numdam.org/item/ASNSP_1968_3_22_4_607_0/
- **D. Gilbarg & N. S. Trudinger**, *Elliptic Partial Differential Equations of Second Order*, Springer. https://doi.org/10.1007/978-3-642-61798-0
- **H. Dong & D. Kim (2011)**, *On the L<sup>p</sup>-solvability of higher order parabolic and elliptic systems with BMO coefficients*, *Arch. Ration. Mech. Anal.* 199, 889–941, Theorem 2.11. https://arxiv.org/abs/1003.0969
- **M. Taylor**, *The Dirichlet-to-Neumann Map and Fractal Variants*, Sections 2.1–2.3. https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2018/04/dton.pdf
- **W. Arendt, I. Chalendar & R. Eymard (2022)**, *Lions’ representation theorem and applications*, Theorem 5.4. https://arxiv.org/abs/2204.04414
- **A. F. M. ter Elst & E. M. Ouhabaz (2025)**, *Commutator estimates and Poisson bounds for Dirichlet-to-Neumann operators with variable coefficients*, `arXiv:2404.18272v2`, Theorem 1.1 and Section 9. https://arxiv.org/abs/2404.18272
