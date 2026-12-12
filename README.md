# Non-degeneracy of harmonic extension on Sierpiński gaskets

This Lean 4 project proves the finite-graph formulation of Hino’s non-degeneracy conjecture for the canonical harmonic structure. For every dimension $d \ge 2$ and level $k \ge 2$, **every first-level harmonic extension matrix is invertible**. Consequently, a harmonic function that is constant on any cell is constant everywhere.

Hino describes the problem in [Section 5, immediately before Theorem 5.6](https://arxiv.org/abs/0906.4251), using the extension maps of equation (4.5). The [planar case](https://doi.org/10.4171/JFG/73) was proved by Konstantinos Tsougkas.

## What Lean checks

[Statement.lean](Statement.lean) states the problem using only Mathlib. The integer vectors are scaled barycentric coordinates. Each cell has vertices $x+e_i$ with $\sum_j x_j=k-1$. Transferring one unit between coordinates enumerates the neighbors in the canonical graph.

[The proof](GasketNondegeneracy.lean) identifies restriction of harmonic functions with matrix multiplication (`Gasket.extension_apply`), proves bijectivity (`Gasket.extension_bijective`) and treats arbitrary finite cell addresses (`Gasket.word_constant`). [Certificate.lean](Certificate.lean) checks the proof against the separate statement and checks its axioms.

## Verify

With [Lean and Elan](https://lean-lang.org/install/) installed, run these commands from the repository root. Lean and Mathlib are pinned to v4.32.0.

```powershell
lake exe cache get
lake build
lake env leanchecker --verbose Statement GasketNondegeneracy Certificate
```

The certificate uses only `propext`, `Classical.choice` and `Quot.sound`.

The higher-dimensional argument and Lean formalization were developed with OpenAI Codex.
