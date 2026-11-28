# Cowling’s axisymmetric antidynamo theorem

**Work in progress.** This repository documents an experiment with GPT Astra 6.2 and the Lean theorem prover. The full proof of Theorem 2 is still being formalized.

[Read the paper (PDF)](outputs/cowling-energy-proof.pdf) · [LaTeX source](outputs/cowling-energy-proof.tex) · [Lean project](outputs/cowling-lean/) · [Download the Lean sources (ZIP)](outputs/cowling-lean.zip)

This research note studies whether an axisymmetric magnetic field can retain energy in a moving conductor surrounded by vacuum. An enclosed toroidal cavity can carry magnetic flux. Global Faraday testing accounts for this flux as part of the evolution.

Theorem 1 treats classical solutions. Theorem 2, in Section 8, states existence, uniqueness, and exponential decay of total magnetic energy for finite-energy weak solutions under the stated geometric and coefficient assumptions. The energy includes the conductor, the exterior vacuum, and each cavity. The estimate allows compressible flow and measurable time dependence. The note is a research draft awaiting independent review.

## Lean verification

Lean constructs a global test field for each bounded vacuum cavity separated from the axis. For every finite-energy weak solution, it proves the integrated balance between the change in the cavity moment, conductor storage and electromotive forcing. It also bounds the sum of the projected cavity energies by the total magnetic energy. [Cavity proofs](outputs/cowling-lean/Cowling/WeakCavity.lean)

For every finite-energy Faraday solution, Lean constructs a unique variational poloidal potential in the cylindrical energy space. Its curl has the same pairings as the magnetic field against every meridional energy curl. The construction uses the physical volume factor $2\pi r$. Lean proves the global Ampère identity for this potential against smooth compact azimuthal profiles using the solution’s actual current. The positive part of the potential above any multiple of the transmission barrier is an admissible spatial test across the conductor, exterior vacuum and cavities. Identifying its curl with the full physical meridional field and testing its time evolution remain open. [Energy reconstruction](outputs/cowling-lean/Cowling/WeakCylindrical.lean) · [Ampère identity and barrier comparison](outputs/cowling-lean/Cowling/WeakPoloidalAmpere.lean) · [Positive-part proof](outputs/cowling-lean/Cowling/WeakPositivePart.lean) · [Axis and infinity cutoffs](outputs/cowling-lean/Cowling/WeakPoloidalDensity.lean)

Lean also derives a signed toroidal balance directly from Faraday’s law for smooth axisymmetric tests whose circulation takes a separate constant value on each selected off-axis cavity and vanishes in the remaining open vacuum. Lean constructs such a test for every prescribed vector of values on finitely many bounded off-axis cavities. The storage includes the conductor and every selected cavity moment. Both weak derivatives of the toroidal amplitude are identified by testing the physical current. The weighted unsigned-mass estimate still assumes the regularized nonlinear balance. [Toroidal balance and current identities](outputs/cowling-lean/Cowling/WeakToroidalBalance.lean) · [Prescribed cavity values](outputs/cowling-lean/Cowling/WeakToroidalTraces.lean) · [Weighted mass estimate](outputs/cowling-lean/Cowling/WeakToroidalFlux.lean)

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
