# Public Exposition and Specification Audit — Erdős Problem #1015

**Author:** Tyler Wildberger (solo formalization; `coauthored_with_anugya: false`)  
**Target Specification:** `FormalConjectures/ErdosProblems/1015.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` (`google-deepmind/formal-conjectures`, Apache-2.0)  
**Primary Literature Sources:**
- Stefan A. Burr, Paul Erdős, and Joel H. Spencer, *"Ramsey theorems for multiple copies of graphs"*, *Transactions of the American Mathematical Society* **209** (1975), 87–99, DOI `10.1090/S0002-9947-1975-0379282-9`
- Paul Erdős, *"Some unsolved problems in graph theory and combinatorial analysis"*, *Combinatorial Mathematics and its Applications* (Proc. Conf., Oxford, 1969), Academic Press (1971), 97–109
- John W. Moon, *"Disjoint triangles in chromatic graphs"*, *Mathematics Magazine* **39** (1966), 259–261  
**Toolchain:** Lean `v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` · Palomar `v0.4`  
**Axiom Footprint:** `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` `native_decide`)

---

## 1. Specification Fidelity Audit

`Challenge.lean` isolates the stock-Mathlib specification for `SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey` (from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`), and `namespace Erdos1015` (from `FormalConjectures/ErdosProblems/1015.lean`), replacing only the `FormalConjectures.Util.ProblemImports` umbrella import with explicit stock-Mathlib imports.

All five public definitions (`SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey`, `Erdos1015.CanLeave`, `Erdos1015.f`, `Erdos1015.erdos_1015.answer`) and all four public theorems match upstream `google-deepmind/formal-conjectures` token-for-token:

| Declaration | Upstream Statement (`namespace Erdos1015`) | Status |
| :--- | :--- | :--- |
| `erdos_1015` | `∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n` | Proved unconditionally (`n ≥ max (R(t, t - 1) - 1) (R(L, L))`) |
| `erdos_1015.variants.linear` | `¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t` | Proved unconditionally |
| `erdos_1015.variants.root` | `¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop, (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε` | Proved unconditionally |
| `erdos_1015.variants.upper` | `∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t` | Proved unconditionally (`C = 1`, for all `n : ℕ`) |

### Non-Vacuity of `Nat.sInf`

Both `SimpleGraph.graphRamsey` and `Erdos1015.f` use `sInf` on `Set ℕ`, which returns `0` if the defining set is empty. The formalization explicitly proves non-emptiness of both defining sets:
1. `Erdos1015Proofs.ramseySet_nonempty` (`RamseyBounds.lean`): proves `{ n : ℕ | HasRamseyProp k l n }.Nonempty` for every `k, l : ℕ` via the Erdős–Szekeres binomial recurrence `hasRamseyProp_succ_choose`, establishing `hasRamseyProp_ramseyNum` via `Nat.sInf_mem`.
2. `Erdos1015Proofs.canLeaveAux_self` (`PackingTheorem.lean`): proves `CanLeaveAux t n n` via the empty packing `P = ∅`, establishing `canLeaveAux_fAux` via `Nat.sInf_mem`.

`Audit.lean` performs two compile-time checks at elaboration time:
1. Runs `Lean.collectAxioms` across all four `Erdos1015.*` theorems and throws an error on any axiom outside `{propext, Classical.choice, Quot.sound}`.
2. Reads `Challenge.lean` and `Solution.lean` directly and asserts that the entire definition block from `namespace SimpleGraph` through `erdos_1015.answer` is byte-for-byte identical.

---

## 2. Mathematical Proof Architecture

| File | Role |
| :--- | :--- |
| `Challenge.lean` | Frozen stock-Mathlib challenge boundary (`sorry` in the four target theorems only) |
| `Solution.lean` | Byte-for-byte `Challenge.lean` prefix discharging all four targets |
| `Audit.lean` | Compile-time `collectAxioms` + prefix-equality audit |
| `Erdos1015Proofs.lean` | Barrel module re-exporting `RamseyBounds` and `PackingTheorem` |
| `Erdos1015Proofs/RamseyBounds.lean` | `completeGraph (Fin k) ⊑ C ↔ ∃ K, C.IsNClique k K`, Erdős–Szekeres `R(a+1, b+1) ≤ C(a+b, a)`, `R(t, t) ≤ 4^t`, symmetry, monotonicity, and Erdős's 1947 finite double-counting exponential lower bound `2^(k/3) < R(k, k)` for `k ≥ 5` |
| `Erdos1015Proofs/PackingTheorem.lean` | Greedy pre-packing (`f(t, n) ≤ 4^t`), red-join extremal lower bound (`answer ≤ f`), three-case monochromatic reservoir absorption (`f ≤ answer` eventually), mod-`t` congruence reduction, and disproofs of linear and `t`-th root growth |

### 2.1 Classical Ramsey Bounds (`RamseyBounds.lean`)

1. **Clique Containment Bridge (`isContained_completeGraph_iff`):** Uses Mathlib's `SimpleGraph.not_cliqueFree_iff_top_isContained` to equate `(completeGraph (Fin k)).IsContained G` with `∃ K : Finset V, G.IsNClique k K`.
2. **Erdős–Szekeres Upper Bound (`hasRamseyProp_succ_choose`, `ramseyNum_diag_le_four_pow`):** Proves `R(a + 1, b + 1) ≤ (a + b).choose a` by double induction on `(a, b)`, deducing `R(t, t) ≤ (2t - 2).choose (t - 1) ≤ 2^(2t - 2) ≤ 4^t` for all `t ≥ 1`.
3. **Erdős 1947 Finite Double-Counting Lower Bound (`lt_ramseyNum_of_double_count`, `two_pow_le_ramseyNum_sub_one`):** Encodes graphs on `Fin N` as subsets of `upperPairs N` (`(upperPairs N).powerset.card = 2^(N.choose 2)`). Each `k`-subset `K` admits `2^(|U| - k.choose 2)` red-clique extensions and `2^(|U| - k.choose 2)` blue-clique extensions, yielding `N < R(k, k)` whenever `2 * N.choose k < 2^(k.choose 2)`. For `k ≥ 5` and `N = 2^(k / 3)`, `N.choose k ≤ N^k` gives `1 + (k / 3) * k < k * (k - 1) / 2`, proving `2^((t - 1) / 3) ≤ R(t, t - 1) - 1` for all `t ≥ 6` without probability measure imports.

### 2.2 Extremal Lower Bound (`answerAux_le_fAux`)

For `t ≥ 3` and `m = R(t, t - 1) - 1 = R(t - 1, t) - 1`, `m < R(t - 1, t)` yields a witness graph `C₀ : SimpleGraph (Fin m)` containing no red `K_{t-1}` and no blue `K_t`. Joining `C₀` on `{0, …, m - 1}` via all-red cross-edges to an all-blue clique `B_set = {m, …, n - 1}` produces `extremalGraph C₀ n`:
- Every `t`-subset contains at most `1` red-connected vertex in `B_set`; `≥ t - 1` vertices in `{0, …, m - 1}` cannot form a red clique in `C₀`, so `extremalGraph C₀ n` contains **zero** red `K_t`'s (`extremalGraph_no_red_clique`).
- No blue `K_t` can straddle the all-red cut or lie inside `C₀`, so every blue `K_t` lies inside `B_set` (`extremalGraph_blue_clique_subset`).
- Consequently any disjoint monochromatic `K_t`-packing covers at most `⌊(n - m) / t⌋ * t` vertices, leaving at least `m + (n - m) % t` vertices uncovered.

### 2.3 Reservoir Absorption Upper Bound (`fAux_eq_answerAux_eventually`)

Fix `t ≥ 3`, `L = t * (R(t, t) * t^2 + 1)`, and `n ≥ max (R(t, t - 1) - 1) (R(L, L))`. By `hasRamseyProp_of_ramseyNum_le` and red/blue duality (`isMonoPacking_symm`), `G` (or `Gᶜ`) contains a blue `L`-clique `B₀`. Greedily packing `Finset.univ \ B₀` leaves `< R(t, t)` leftovers `W₀` satisfying the self-preserving budget invariant `W.card * t * (t - 1) + t ≤ B.card` and `t ∣ B.card`. While `W.card ≥ R(t, t - 1) - 1 + t = R(t - 1, t) + t - 1`, `absorb_step` splits `W` into `W_rich` (`≥ t(t - 1)` blue neighbours in `B`) and `W_poor` (`< t(t - 1)` blue neighbours in `B`):
- **Case 1 (`|W_rich| ≥ t`):** `extract_rich_stars` extracts `t` disjoint blue `K_t`'s centered in `W_rich`, shrinking `|W|` by `t` and `|B|` by `t(t - 1)`.
- **Case 2 (`1 ≤ |W_rich| < t`):** `|W_poor| ≥ R(t - 1, t)` contains either a blue `K_t` (shrinking `|W|` by `t`) or a red `K_{t-1}` `X₁`. Some `b₁ ∈ B` has zero blue edges to `W_poor`, forming a red `K_t` `insert b₁ X₁`, while `w₁ ∈ W_rich` forms a disjoint blue `K_t` `insert w₁ U₁` in `B \ {b₁}`, shrinking both `|W|` and `|B|` by `t`.
- **Case 3 (`|W_rich| = 0`):** Two successive Ramsey extractions on `W` and `W \ X₁` yield either a blue `K_t` or two disjoint red `K_{t-1}`'s `X₁, X₂ ⊆ W`. At least `t` vertices `T ⊆ B` are completely red-adjacent to `W`; pairing `b₁, b₂ ∈ T` with `X₁, X₂` forms two red `K_t`'s while shifting the remaining `t - 2` vertices of `T` into `W`, shrinking `|W|` by `2(t - 1) - (t - 2) = t` and `|B|` by `t`.

Partitioning the remaining `t`-divisible blue reservoir `B₁` via `partition_blue_clique_of_dvd` leaves `|W₁| ≤ m + t - 1` uncovered vertices, which by mod-`t` congruence (`uncovered_le_answerAux_of_le`) satisfies `n - |P| * t ≤ m + (n - m) % t`.

---

## 3. Divergences and Notes

- **Explicit threshold:** `erdos_1015` holds for all `n ≥ max (R(t, t - 1) - 1) (R(L, L))` with `L = t * (R(t, t) * t^2 + 1)`.
- **Universal `4^t` constant:** `erdos_1015.variants.upper` holds with `C = 1` for every `t ≥ 1` and every `n : ℕ`.
- **Divergences from upstream `1015.lean`:** None (`fidelity.divergences: []`).
