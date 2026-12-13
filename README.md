# Erdős 778. Clique game successor exclusions and lower density

This repository provides a standalone Lean 4 / Mathlib formalization of **Malekshahian and Spiro's** results ([arXiv:2410.18304](https://arxiv.org/abs/2410.18304)) on the clique-building game of Erdős Problem 778. If Alice wins `Clique(n)` for some $n \ge 2$, Bob wins on $n+1$ and $n+2$; for $n \ge 3$, Bob also wins on $n+3$; consequently Bob's winning orders have lower density at least $3/4$. The full conjecture that Bob wins for all $n \ge 3$ remains open.

## Formalized declarations

| Kind | Declaration |
| --- | --- |
| Theorems | `Erdos778.erdos_778.variants.clique_succ`, `Erdos778.erdos_778.variants.clique_add_three`, `Erdos778.erdos_778.variants.clique_density`, `Erdos778.clique_three` |
| Definitions | `Set.lowerDensity`, `Erdos778.FirstWins`, `Erdos778.BiasedFirstWins`, `Erdos778.AliceWinsClique` |

## Verification

Run `./verify.sh` at root (`v4.33.1`) or inside `palomar/` (`v4.35.0`) after `lake exe cache get`. Licensed under the Apache License, Version 2.0.
