/-
Copyright 2026 The Formal Conjectures Authors (original `Erdos1015` specification);
2026 Tyler Wildberger (unconditional Lean 4 solution of Erdős Problem #1015).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Erdos1015Proofs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Erdős Problem #1015: Partitioning 2-Coloured Complete Graphs into Monochromatic Cliques (`Solution.lean`)

Unconditional stock-Mathlib formalization matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/1015.lean` in `google-deepmind/formal-conjectures` verbatim on all
definitions (`SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey`, `CanLeave`, `f`,
`erdos_1015.answer`) and proving all four target theorems (`erdos_1015`,
`erdos_1015.variants.linear`, `erdos_1015.variants.root`, `erdos_1015.variants.upper`) with `0`
`sorry`s, `0` custom axioms, and `0` `native_decide`.
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

open Filter

namespace Erdos1015

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/--
`CanLeave t n b` means that in any two-colouring of the edges of $K_n$ there are vertex disjoint
monochromatic copies of $K_t$ (not necessarily of the same colour) that cover all but at most $b$
vertices.

A two-colouring is given by a graph `G` on `Fin n`: the edges of `G` are red and the edges of
`Gᶜ` are blue.
-/
def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/--
$f(t, n)$ is the minimal $b$ such that, in any two-colouring of the edges of $K_n$, the vertices
can be covered by vertex disjoint monochromatic copies of $K_t$ with at most $b$ vertices
remaining.
-/
noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

/--
The value of $f(t, n)$ for large $n$: $R(t,t-1)-1+x$, where $0\leq x<t$ and
$n\equiv R(t,t-1)-1+x\pmod{t}$.
-/
noncomputable def erdos_1015.answer (t n : ℕ) : ℕ :=
  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t

/--
Let $f(t)$ be minimal such that, in any two-colouring of the edges of $K_n$, the vertices can be
partitioned into vertex disjoint monochromatic copies of $K_t$ (not necessarily the same colour)
with at most $f(t)$ vertices remaining. Estimate $f(t)$.

A question of Moon [Mo66b]. The answer depends on $n$, and Erdős presumably intended $n$ to be
sufficiently large depending on $t$. Burr, Erdős, and Spencer [BES75] proved that, for $t\geq 3$
and $n$ sufficiently large depending on $t$, the answer is $R(t,t-1)-1+x$, where $0\leq x<t$ is
such that $n\equiv R(t,t-1)-1+x\pmod{t}$.
-/
theorem erdos_1015 :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n :=
  fun _t ht => Erdos1015Proofs.fAux_eq_answerAux_eventually ht

/--
Is it true that $f(t)\ll t$?

No: $f(t, n)\geq R(t,t-1)-1$ for all large $n$, and $R(t,t-1)$ grows exponentially in $t$.
-/
theorem erdos_1015.variants.linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t :=
  Erdos1015Proofs.variants_linear_aux

/--
Is it true that $f(t)^{1/t}\to 1$?

No: $f(t, n)\geq R(t,t-1)-1$ for all large $n$, and $R(t,t-1)\geq 2^{(t-1)/2}$.
-/
theorem erdos_1015.variants.root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε :=
  Erdos1015Proofs.variants_root_aux

/--
Erdős [Er71] noted that $f(t)\ll 4^t$, by comparing to the Ramsey number $R(t)$.
-/
theorem erdos_1015.variants.upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t :=
  Erdos1015Proofs.variants_upper_aux

end Erdos1015
