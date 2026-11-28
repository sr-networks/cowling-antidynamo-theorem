# Cowling’s axisymmetric antidynamo theorem

**Work in progress.** This repository documents an experiment with GPT Astra 6.2 and the Lean theorem prover. The full proof of Theorem 2 is still being formalized.

[Read the paper (PDF)](outputs/cowling-energy-proof.pdf) · [LaTeX source](outputs/cowling-energy-proof.tex) · [Lean project](outputs/cowling-lean/) · [Download the Lean sources (ZIP)](outputs/cowling-lean.zip)

This research note studies whether an axisymmetric magnetic field can retain energy in a moving conductor surrounded by vacuum. An enclosed toroidal cavity can carry magnetic flux. Global Faraday testing accounts for this flux as part of the evolution.

Theorem 1 treats classical solutions. Theorem 2, in Section 8, states existence, uniqueness, and exponential decay of total magnetic energy for finite-energy weak solutions under the stated geometric and coefficient assumptions. The energy includes the conductor, the exterior vacuum, and each cavity. The estimate allows compressible flow and measurable time dependence. The note is a research draft awaiting independent review.

## Lean verification

Lean constructs a global test field for each bounded vacuum cavity separated from the axis. For every finite-energy weak solution, it proves the integrated balance between the change in the cavity moment, conductor storage and electromotive forcing. It also bounds the sum of the projected cavity energies by the total magnetic energy. [Cavity proofs](outputs/cowling-lean/Cowling/WeakCavity.lean)

For any axisymmetric, distributionally divergence-free field in $L^2(\mathbb R^3)$, Lean proves that the curl of its recovered poloidal potential is its **entire meridional field**. The equality holds in the conductor, exterior vacuum and enclosed cavities together. For a weak solution this applies at the initial time and at every later time at which the field is axisymmetric. Propagation of initial symmetry remains open in Lean. [Full recovery](outputs/cowling-lean/Cowling/WeakFieldRecovery.lean) · [Symmetry-preserving approximation](outputs/cowling-lean/Cowling/WeakSpatialSmoothing.lean)

For every weak solution, the recovered Cartesian potential has a square-integrable time derivative in the conductor’s weighted $L^2$ space. Lean identifies its source with the physical Faraday pairing and proves the unaveraged moving positive-part identity. The comparison across interfaces still requires linking this conductor representative to the cylindrical energy test. [Unaveraged positive-part test](outputs/cowling-lean/Cowling/WeakPoloidalTimeEquation.lean)

Lean proves that the toroidal circulation $A=\rho B_\phi$ is constant in each connected vacuum component at every rotation-symmetric solution time. It vanishes in the exterior and in every component meeting the axis. In a bounded off-axis cavity its value is the physical cavity moment divided by the capacity. Faraday’s law tracks that moment together with conductor storage. [Vacuum and cavity modes](outputs/cowling-lean/Cowling/WeakVacuumCirculation.lean) · [Signed cavity balance](outputs/cowling-lean/Cowling/WeakToroidalTraces.lean)

For a finite-energy solution that is axisymmetric at almost every time, the weighted nonlinear toroidal test is admissible in space and time. On every nonnegative interval Lean proves the change in regularized mass equals the integrated physical Faraday power. Each bounded off-axis cavity contributes its own capacity times the change in its weighted mass. The exterior and cavities meeting the axis contribute zero. The estimate retains the nonnegative meridional Joule term. Strict exponential damping still requires control of the conductor-side normal flux of the adjoint weight. [Admissibility](outputs/cowling-lean/Cowling/WeakWeightedToroidalGraph.lean) · [Mass balance with all cavities](outputs/cowling-lean/Cowling/WeakToroidalDissipation.lean) · [Joule estimate](outputs/cowling-lean/Cowling/WeakToroidalJoule.lean)

Every finite-energy weak solution also satisfies the exact total magnetic energy identity at arbitrary nonnegative endpoints. This identity requires no symmetry assumption. [Magnetic energy identity](outputs/cowling-lean/Cowling/WeakUnaveragedFaraday.lean)

Uniform exponential decay for the original weak solution and existence and uniqueness for every compatible initial field remain open Lean targets. The project pins Lean 4.35.0 and mathlib. [Formalization guide](outputs/cowling-lean/README.md) · [Weak theorem statement](outputs/cowling-lean/Cowling/Weak.lean) · [Verification record](outputs/cowling-lean/verification.json) · [Build and audit log](outputs/cowling-lean/verification.log)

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

The working directory contains earlier proof drafts, development checks, and bibliographic records. The comparison with Kaiser and Tilgner concerns their July 2013 arXiv manuscript. The note cites the 2014 journal article separately. [Working materials](work/README.md) · [Kaiser and Tilgner, arXiv v2 PDF](https://arxiv.org/pdf/1210.7122v2) · [Journal article](https://doi.org/10.1137/130928376)
