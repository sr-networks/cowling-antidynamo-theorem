# Cowling dependency for Lean 4.35.0

This branch adapts the Lean formalization of *Elliptic Regularity* by Scott Armstrong, Tuomo Kuusi and Amélie Loher. The original release is available in the [upstream repository](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002). The upstream copyright and Apache 2.0 license apply. See [the software citation](CITATION.cff).

The toolchain, Lake dependency and manifest use Lean 4.35.0 and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The marked changes update imports, measure restriction arguments, a namespace and fiber types for this mathlib version. The Cowling project uses the local Calderón–Zygmund estimate on balls. To verify its dependency graph, run `lake build EllipticRegularity.CalderonZygmund.IdentityBall`.
