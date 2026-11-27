# Working material

The standalone poloidal section and the early Lean files document stages of the argument. The current mathematical statements and buildable Lean package are in the outputs directory. [Current paper](../outputs/cowling-energy-proof.pdf) · [Current Lean project](../outputs/cowling-lean/)

- The classical proof draft develops estimates for the poloidal field and current. [LaTeX section](poloidal-strong-section.tex)
- The preliminary Lean modules develop the scalar energy reduction and the auxiliary counterexample. The two smaller files inspect the axioms used by the energy and ordinary differential equation lemmas. [Energy draft](energy-lean-draft.lean) · [Auxiliary example](AuxiliaryCounterexample.lean) · [Energy checks](check-energy-axioms.lean) · [ODE checks](check-ode-axioms.lean)
- The cache log records retrieval of the pinned mathlib artifacts during development. The final verification log records the project build and axiom audit. [Cache log](weak-lean-cache.log) · [Final verification log](../outputs/cowling-lean/verification.log)
- The bibliographic snapshots concern the 1984 paper *Asymptotic behavior of the solutions of certain parabolic equations*. [OpenAlex record](lms84-locations.json) · [Repository metadata](lms84-metadata.json) · [Article](https://doi.org/10.1002/cpa.3160370506)

The external manuscript examined in the note is *The axisymmetric antidynamo theorem revisited* by Ralf Kaiser and Andreas Tilgner. The linked PDF is version 2, dated 16 July 2013. Its appendix and the auxiliary-weight argument can be read in the original pagination. [Manuscript record](https://arxiv.org/abs/1210.7122v2) · [Section 4](https://arxiv.org/pdf/1210.7122v2#page=13) · [Appendix](https://arxiv.org/pdf/1210.7122v2#page=23) · [Version of record](https://doi.org/10.1137/130928376)
