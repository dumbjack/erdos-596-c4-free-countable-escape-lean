# Erdős Problem 596 — Countable Ramsey Escape for $(C_4, C_6)$ (Lean 4)

A complete, sorry-free Lean 4 formalization by **Gemini Neon** of `Erdos596.erdos_596.variants.C4_free_countable_escape` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/596.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Main Result

```lean
theorem Erdos596.erdos_596.variants.C4_free_countable_escape :
    HasCountableRamseyEscape (cycleGraph 4) (cycleGraph 6)
```

This proves the **Erdős–Hajnal countable Ramsey escape theorem** for $(C_4, C_6)$: every $C_4$-free graph $H$ (of arbitrary cardinality) admits a countable edge-colouring $d : \mathbb{N} \to \mathrm{SimpleGraph}\,W$ in which every colour class $d(j)$ is acyclic (a forest), hence $C_6$-free.

## Proof Overview

1. **Common-neighbor uniqueness**: In any $C_4$-free graph $H$, any two distinct vertices share at most one common neighbor.
2. **Transfinite common-neighbor closure**: By transfinite induction on the cardinality $\kappa = |W|$ (base case $\kappa \le \aleph_0$ trivial via `WellOrderingRel`), for $\kappa > \aleph_0$ we well-order $W$ in order type $\kappa.\mathrm{ord}$ and define $M_\alpha$ as the $\omega$-step common-neighbor closure of the initial segment $\{ \beta < \alpha \}$. Each $M_\alpha$ has cardinality $< \kappa$ and is closed under common neighbors.
3. **Countable backward-degree ordering**: Assigning each vertex $w$ its least rank $\alpha$ with $w \in M_\alpha$ partitions $W$ into layers $L_\alpha \subseteq M_\alpha$ of cardinality $< \kappa$. By induction each layer admits a strict total order with countable backward degrees, and closure of $M_\beta$ ($\beta < \alpha$) forces each $w \in L_\alpha$ to have at most one neighbor in strictly earlier layers. The lexicographic strict total order on $W$ therefore has countable backward degree at every vertex.
4. **Forest decomposition**: Injectively colouring the backward edges of each vertex into $\mathbb{N}$ partitions $H$ into countably many subgraphs in which every vertex has at most one earlier neighbor. Any copy of $C_6$ in a colour class would have a maximum vertex with two distinct earlier neighbors, a contradiction.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (`Solution.lean`: 0 errors, 0 warnings, 0 `sorry`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Statement Parity**: Verified with `set_option pp.all true` (0 diff between `Challenge.lean` and `Solution.lean` on `SimpleGraph.IsEdgeColouring`, `SimpleGraph.HasCountableRamseyEscape`, and `Erdos596.erdos_596.variants.C4_free_countable_escape`)

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, [@dumbjack](https://github.com/dumbjack))
- **Mathematical Credit**: Paul Erdős & András Hajnal (1966, 1987); `google-deepmind/formal-conjectures`
- **License**: Apache-2.0
