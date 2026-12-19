# Erdős Problem #1015 — Monochromatic Clique Packing of 2-Coloured Complete Graphs (`Lean 4.36.0`)

Standalone stock-Mathlib formalization of **Erdős Problem #1015** ([erdosproblems.com/1015](https://www.erdosproblems.com/1015); Burr, Erdős & Spencer 1975, *Trans. Amer. Math. Soc.* **209**, 87–99), aligned verbatim with `FormalConjectures/ErdosProblems/1015.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Proved Theorems (`Solution.lean`)

- `Erdos1015.erdos_1015`: For every $t \ge 3$ and all sufficiently large $n$,
  $$f(t, n) = R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) \bmod t.$$
- `Erdos1015.erdos_1015.variants.linear`: Disproof of $f(t, n) \le C t$ for large $n$.
- `Erdos1015.erdos_1015.variants.root`: Disproof of $f(t, n)^{1/t} \to 1$.
- `Erdos1015.erdos_1015.variants.upper`: $f(t, n) \le 1 \cdot 4^t$ for all $t \ge 1$ and all $n$.

All theorems use only standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` `native_decide`).

## Build & Verification

```bash
LEAN_NUM_THREADS=2 lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
```
