/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Classical Two-Colour Ramsey API, Erdős–Szekeres Upper Bound, and Erdős 1947 Exponential Lower Bound

Provides the stock-Mathlib foundation for `Erdos1015Proofs`:
1. Exact equivalence between `completeGraph (Fin k) ⊑ G` and `∃ K : Finset V, G.IsNClique k K`.
2. Erdős–Szekeres binomial upper bound `ramseyNum k l ≤ (k - 1 + (l - 1)).choose (k - 1)` and
   `ramseyNum t t ≤ 4 ^ t`, proving non-vacuity (`Nat.sInf` attainment) of `classicalRamsey`.
3. Symmetry `ramseyNum k l = ramseyNum l k`, monotonicity, and induced-subset Ramsey extraction on
   any `S : Finset V` with `ramseyNum k l ≤ S.card`.
4. Erdős's 1947 finite double-counting exponential lower bound `2 ^ (k / 3) < ramseyNum k k` for
   all `k ≥ 5` (`0` probability measure machinery required).
-/

@[expose] public section

namespace Erdos1015Proofs

open SimpleGraph

/-- Exact mirror of `SimpleGraph.graphRamsey` (`Challenge.lean` / `Solution.lean`). -/
noncomputable def graphRamseyAux {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- Exact mirror of `SimpleGraph.classicalRamsey` (`Challenge.lean` / `Solution.lean`). -/
noncomputable def ramseyNum (k l : ℕ) : ℕ :=
  graphRamseyAux (completeGraph (Fin k)) (completeGraph (Fin l))

/-- Vertex-subset clique formulation of the `(k, l)`-Ramsey property at order `n`. -/
def HasRamseyProp (k l n : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n),
    (∃ K : Finset (Fin n), C.IsNClique k K) ∨ (∃ K : Finset (Fin n), Cᶜ.IsNClique l K)

lemma isContained_completeGraph_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (completeGraph (Fin k)).IsContained G ↔ ∃ K : Finset V, G.IsNClique k K := by
  rw [← G.not_cliqueFree_iff_top_isContained k]
  unfold SimpleGraph.CliqueFree
  push Not
  rfl

lemma mem_ramseySet_iff (k l n : ℕ) :
    (∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ) ↔
    HasRamseyProp k l n := by
  simp only [isContained_completeGraph_iff, HasRamseyProp]

lemma ramseyNum_eq_sInf (k l : ℕ) :
    ramseyNum k l = sInf { n : ℕ | HasRamseyProp k l n } := by
  unfold ramseyNum graphRamseyAux
  congr 1
  ext n
  exact mem_ramseySet_iff k l n

/-- Transport an `r`-clique along an injective vertex map that preserves adjacency. -/
lemma isNClique_map_of_adj {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H : SimpleGraph U} {G : SimpleGraph V} {r : ℕ} {K : Finset U}
    (f : U ↪ V) (hf : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y → G.Adj (f x) (f y))
    (hK : H.IsNClique r K) :
    G.IsNClique r (K.map f) := by
  rw [isNClique_iff] at hK ⊢
  refine ⟨?_, by rw [Finset.card_map, hK.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_coe.mp ha with ha'
  rcases Finset.mem_coe.mp hb with hb'
  rcases Finset.mem_map.mp ha' with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => hab (congrArg f h)
  exact hf x hx y hy hxy (hK.1 hx hy hxy)

/-- Pull back a graph on `V` along an embedding `e : Fin m ↪ V`. -/
def pullbackGraph {V : Type*} (G : SimpleGraph V) {m : ℕ} (e : Fin m ↪ V) :
    SimpleGraph (Fin m) where
  Adj i j := G.Adj (e i) (e j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => G.loopless.irrefl (e i) h⟩

lemma pullbackGraph_compl_adj {V : Type*} (G : SimpleGraph V) {m : ℕ} (e : Fin m ↪ V)
    (i j : Fin m) :
    (pullbackGraph G e)ᶜ.Adj i j ↔ Gᶜ.Adj (e i) (e j) := by
  simp [SimpleGraph.compl_adj, pullbackGraph, e.injective.eq_iff]

/-- If `HasRamseyProp k l m` holds, then ANY subset `S : Finset V` of size `m` in ANY graph `G`
contains either a `k`-clique in `G` or an `l`-clique in `Gᶜ`. -/
lemma exists_clique_of_hasRamseyProp_card_eq {V : Type*} [DecidableEq V]
    {k l m : ℕ} (hR : HasRamseyProp k l m) (G : SimpleGraph V)
    {S : Finset V} (hS : S.card = m) :
    (∃ K : Finset V, K ⊆ S ∧ G.IsNClique k K) ∨
    (∃ K : Finset V, K ⊆ S ∧ Gᶜ.IsNClique l K) := by
  let eqv : S ≃ Fin m := S.equivFinOfCardEq hS
  let emb : Fin m ↪ V := eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hemb_mem : ∀ i : Fin m, emb i ∈ S := fun i => (eqv.symm i).2
  rcases hR (pullbackGraph G emb) with ⟨K, hK⟩ | ⟨K, hK⟩
  · left
    refine ⟨K.map emb, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
      exact hemb_mem i
    · exact isNClique_map_of_adj emb (fun _ _ _ _ _ h => h) hK
  · right
    refine ⟨K.map emb, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
      exact hemb_mem i
    · exact isNClique_map_of_adj emb
        (fun x _ y _ _ h => (pullbackGraph_compl_adj G emb x y).mp h) hK

/-- Subset Ramsey extraction when `m ≤ S.card`. -/
lemma exists_clique_of_hasRamseyProp {V : Type*} [DecidableEq V]
    {k l m : ℕ} (hR : HasRamseyProp k l m) (G : SimpleGraph V)
    {S : Finset V} (hS : m ≤ S.card) :
    (∃ K : Finset V, K ⊆ S ∧ G.IsNClique k K) ∨
    (∃ K : Finset V, K ⊆ S ∧ Gᶜ.IsNClique l K) := by
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hS
  rcases exists_clique_of_hasRamseyProp_card_eq hR G hS'_card with
    ⟨K, hKS', hK⟩ | ⟨K, hKS', hK⟩
  · exact Or.inl ⟨K, hKS'.trans hS'_sub, hK⟩
  · exact Or.inr ⟨K, hKS'.trans hS'_sub, hK⟩

lemma hasRamseyProp_mono {k l m n : ℕ} (hmn : m ≤ n) (hm : HasRamseyProp k l m) :
    HasRamseyProp k l n := by
  intro C
  have hcard : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hmn
  rcases exists_clique_of_hasRamseyProp hm C hcard with ⟨K, _, hK⟩ | ⟨K, _, hK⟩
  · exact Or.inl ⟨K, hK⟩
  · exact Or.inr ⟨K, hK⟩

lemma hasRamseyProp_zero_left (l : ℕ) : HasRamseyProp 0 l 0 :=
  fun _ => Or.inl ⟨∅, by simp⟩

lemma hasRamseyProp_zero_right (k : ℕ) : HasRamseyProp k 0 0 :=
  fun _ => Or.inr ⟨∅, by simp⟩

lemma hasRamseyProp_one_left (l : ℕ) : HasRamseyProp 1 l 1 :=
  fun _ => Or.inl ⟨{0}, by simp⟩

lemma hasRamseyProp_one_right (k : ℕ) : HasRamseyProp k 1 1 :=
  fun _ => Or.inr ⟨{0}, by simp⟩

/-- **Erdős–Szekeres Inductive Step:** `HasRamseyProp (k + 1) l m₁` and `HasRamseyProp k (l + 1) m₂`
with `1 ≤ m₁` and `1 ≤ m₂` imply `HasRamseyProp (k + 1) (l + 1) (m₁ + m₂)`. -/
lemma hasRamseyProp_step {k l m₁ m₂ : ℕ} (hm₁_pos : 1 ≤ m₁) (_hm₂_pos : 1 ≤ m₂)
    (h₁ : HasRamseyProp k (l + 1) m₁) (h₂ : HasRamseyProp (k + 1) l m₂) :
    HasRamseyProp (k + 1) (l + 1) (m₁ + m₂) := by
  classical
  intro C
  let v₀ : Fin (m₁ + m₂) := ⟨0, by omega⟩
  let rest : Finset (Fin (m₁ + m₂)) := Finset.univ.erase v₀
  let S_red : Finset (Fin (m₁ + m₂)) := rest.filter (fun u => C.Adj v₀ u)
  let S_blue : Finset (Fin (m₁ + m₂)) := rest.filter (fun u => ¬ C.Adj v₀ u)
  have hcard_rest : rest.card = m₁ + m₂ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  have hsum : S_red.card + S_blue.card = m₁ + m₂ - 1 := by
    rw [← hcard_rest]
    exact Finset.card_filter_add_card_filter_not (s := rest) (p := fun u => C.Adj v₀ u)
  by_cases hred : m₁ ≤ S_red.card
  · rcases exists_clique_of_hasRamseyProp h₁ C hred with ⟨K, hKS, hK⟩ | ⟨K, _, hK⟩
    · left
      refine ⟨insert v₀ K, hK.insert fun u hu => ?_⟩
      exact (Finset.mem_filter.mp (hKS hu)).2
    · exact Or.inr ⟨K, hK⟩
  · have hblue : m₂ ≤ S_blue.card := by omega
    rcases exists_clique_of_hasRamseyProp h₂ C hblue with ⟨K, _, hK⟩ | ⟨K, hKS, hK⟩
    · exact Or.inl ⟨K, hK⟩
    · right
      refine ⟨insert v₀ K, hK.insert fun u hu => ?_⟩
      have hmem := Finset.mem_filter.mp (hKS hu)
      have hne : u ≠ v₀ := Finset.ne_of_mem_erase hmem.1
      rw [SimpleGraph.compl_adj]
      exact ⟨hne.symm, hmem.2⟩

/-- **Erdős–Szekeres Binomial Bound:** For all `a, b : ℕ`,
`HasRamseyProp (a + 1) (b + 1) ((a + b).choose a)`. -/
lemma hasRamseyProp_succ_choose : ∀ a b : ℕ,
    HasRamseyProp (a + 1) (b + 1) ((a + b).choose a)
  | 0, b => by simpa using hasRamseyProp_one_left (b + 1)
  | a + 1, 0 => by simpa using hasRamseyProp_one_right (a + 2)
  | a + 1, b + 1 => by
      have hEq : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have h2 : a + (b + 1) = a + b + 1 := by omega
        have h3 : a + 1 + b = a + b + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
      rw [hEq]
      have hpos₁ : 1 ≤ (a + (b + 1)).choose a :=
        Nat.choose_pos (by omega)
      have hpos₂ : 1 ≤ (a + 1 + b).choose (a + 1) :=
        Nat.choose_pos (by omega)
      exact hasRamseyProp_step hpos₁ hpos₂
        (hasRamseyProp_succ_choose a (b + 1))
        (hasRamseyProp_succ_choose (a + 1) b)

lemma ramseySet_nonempty (k l : ℕ) : { n : ℕ | HasRamseyProp k l n }.Nonempty := by
  cases k with
  | zero => exact ⟨0, hasRamseyProp_zero_left l⟩
  | succ a =>
    cases l with
    | zero => exact ⟨0, hasRamseyProp_zero_right (a + 1)⟩
    | succ b => exact ⟨(a + b).choose a, hasRamseyProp_succ_choose a b⟩

/-- `HasRamseyProp k l (ramseyNum k l)` holds unconditionally for all `k, l : ℕ`. -/
theorem hasRamseyProp_ramseyNum (k l : ℕ) : HasRamseyProp k l (ramseyNum k l) := by
  rw [ramseyNum_eq_sInf]
  exact Nat.sInf_mem (ramseySet_nonempty k l)

theorem hasRamseyProp_of_ramseyNum_le {k l n : ℕ} (h : ramseyNum k l ≤ n) :
    HasRamseyProp k l n :=
  hasRamseyProp_mono h (hasRamseyProp_ramseyNum k l)

/-- Subset Ramsey extraction directly from `ramseyNum k l ≤ S.card`. -/
theorem exists_clique_of_ramseyNum_le {V : Type*} [DecidableEq V]
    {k l : ℕ} (G : SimpleGraph V) {S : Finset V} (hS : ramseyNum k l ≤ S.card) :
    (∃ K : Finset V, K ⊆ S ∧ G.IsNClique k K) ∨
    (∃ K : Finset V, K ⊆ S ∧ Gᶜ.IsNClique l K) :=
  exists_clique_of_hasRamseyProp (hasRamseyProp_ramseyNum k l) G hS

theorem ramseyNum_le_iff {k l n : ℕ} :
    ramseyNum k l ≤ n ↔ HasRamseyProp k l n := by
  constructor
  · exact hasRamseyProp_of_ramseyNum_le
  · intro h
    rw [ramseyNum_eq_sInf]
    exact Nat.sInf_le h

/-- Symmetry of classical two-colour Ramsey numbers: `R(k, l) = R(l, k)`. -/
theorem ramseyNum_symm (k l : ℕ) : ramseyNum k l = ramseyNum l k := by
  have hiff : ∀ n : ℕ, HasRamseyProp k l n ↔ HasRamseyProp l k n := by
    intro n
    constructor <;> intro h C
    · rcases h Cᶜ with ⟨K, hK⟩ | ⟨K, hK⟩
      · exact Or.inr ⟨K, hK⟩
      · rw [compl_compl] at hK
        exact Or.inl ⟨K, hK⟩
    · rcases h Cᶜ with ⟨K, hK⟩ | ⟨K, hK⟩
      · exact Or.inr ⟨K, hK⟩
      · rw [compl_compl] at hK
        exact Or.inl ⟨K, hK⟩
  rw [ramseyNum_eq_sInf, ramseyNum_eq_sInf]
  congr 1
  ext n
  exact hiff n

/-- Monotonicity of `ramseyNum` in both arguments (`1 ≤ k₁` or `k₁ = 0`). -/
lemma isNClique_subset_of_le {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} {K : Finset V}
    (hle : k₁ ≤ k₂) (hK : G.IsNClique k₂ K) :
    ∃ K' : Finset V, K' ⊆ K ∧ G.IsNClique k₁ K' := by
  rw [isNClique_iff] at hK
  have hle' : k₁ ≤ K.card := hK.2 ▸ hle
  obtain ⟨K', hsub, hcard⟩ := Finset.exists_subset_card_eq hle'
  exact ⟨K', hsub, ⟨hK.1.subset (Finset.coe_subset.mpr hsub), hcard⟩⟩

theorem ramseyNum_mono {k₁ k₂ l₁ l₂ : ℕ} (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) :
    ramseyNum k₁ l₁ ≤ ramseyNum k₂ l₂ := by
  rw [ramseyNum_le_iff]
  intro C
  rcases hasRamseyProp_ramseyNum k₂ l₂ C with ⟨K, hK⟩ | ⟨K, hK⟩
  · obtain ⟨K', _, hK'⟩ := isNClique_subset_of_le hk hK
    exact Or.inl ⟨K', hK'⟩
  · obtain ⟨K', _, hK'⟩ := isNClique_subset_of_le hl hK
    exact Or.inr ⟨K', hK'⟩

theorem ramseyNum_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) : 1 ≤ ramseyNum k l := by
  by_contra hlt
  have h0 : ramseyNum k l = 0 := by omega
  have hR := hasRamseyProp_ramseyNum k l
  rw [h0] at hR
  rcases hR (⊥ : SimpleGraph (Fin 0)) with ⟨K, hK⟩ | ⟨K, hK⟩
  · have hc : K.card ≤ 0 := by
      simpa using Finset.card_le_univ K
    have hkK : K.card = k := hK.card_eq
    omega
  · have hc : K.card ≤ 0 := by
      simpa using Finset.card_le_univ K
    have hlK : K.card = l := hK.card_eq
    omega

theorem ramseyNum_ge_left {k l : ℕ} (_hk : 1 ≤ k) (hl : 2 ≤ l) : k ≤ ramseyNum k l := by
  by_contra hlt
  have hm : ramseyNum k l < k := by omega
  -- On `Fin (ramseyNum k l)`, the complete graph `⊤` has `(⊤)ᶜ = ⊥` (no `2`-cliques!) and `< k` vertices!
  rcases hasRamseyProp_ramseyNum k l (⊤ : SimpleGraph (Fin (ramseyNum k l))) with
    ⟨K, hK⟩ | ⟨K, hK⟩
  · have hc : K.card ≤ ramseyNum k l := by
      simpa using Finset.card_le_univ K
    have := hK.card_eq
    omega
  · rw [compl_top] at hK
    rw [isNClique_bot_iff] at hK
    omega

/-- **Diagonal Ramsey `4 ^ t` Bound:** For every `t ≥ 1`, `ramseyNum t t ≤ 4 ^ t`. -/
theorem ramseyNum_diag_le_four_pow {t : ℕ} (ht : 1 ≤ t) :
    ramseyNum t t ≤ 4 ^ t := by
  have h1 : ramseyNum t t ≤ (t - 1 + (t - 1)).choose (t - 1) := by
    rw [ramseyNum_le_iff]
    have ht_eq : t - 1 + 1 = t := by omega
    simpa [ht_eq] using hasRamseyProp_succ_choose (t - 1) (t - 1)
  have h2 : (t - 1 + (t - 1)).choose (t - 1) ≤ 2 ^ (t - 1 + (t - 1)) :=
    Nat.choose_le_two_pow _ _
  have h3 : 2 ^ (t - 1 + (t - 1)) ≤ 4 ^ t := by
    have hexp : t - 1 + (t - 1) ≤ 2 * t := by omega
    calc 2 ^ (t - 1 + (t - 1)) ≤ 2 ^ (2 * t) :=
          Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 ^ 2) ^ t := Nat.pow_mul 2 2 t
      _ = 4 ^ t := by norm_num
  exact h1.trans (h2.trans h3)

/-! ## Erdős's 1947 Finite Double-Counting Exponential Lower Bound -/

/-- Elementary `N.choose k ≤ N ^ k` bound (`0` factorial division needed). -/
lemma choose_le_pow : ∀ (N k : ℕ), N.choose k ≤ N ^ k
  | _, 0 => by simp
  | 0, k + 1 => by simp
  | N + 1, k + 1 => by
      rw [Nat.choose_succ_succ]
      by_cases hk0 : k = 0
      · subst hk0; simp [Nat.add_comm]
      · calc N.choose k + N.choose (k + 1)
            ≤ N ^ k + N ^ (k + 1) := add_le_add (choose_le_pow N k) (choose_le_pow N (k + 1))
          _ = N ^ k * (1 + N) := by ring
          _ ≤ (N + 1) ^ k * (N + 1) := by
              have h1 : N ^ k ≤ (N + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ N) k
              have h2 : 1 + N = N + 1 := Nat.add_comm 1 N
              rw [h2]
              exact Nat.mul_le_mul_right (N + 1) h1
          _ = (N + 1) ^ (k + 1) := by ring

/-- Upper-triangular vertex pairs `(u, v)` (`u < v`) on `Fin N`. -/
def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Upper-triangular pairs inside a subset `K : Finset (Fin N)`. -/
def cliquePairs {N : ℕ} (K : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (upperPairs N).filter fun p => p.1 ∈ K ∧ p.2 ∈ K

lemma cliquePairs_subset_upperPairs {N : ℕ} (K : Finset (Fin N)) :
    cliquePairs K ⊆ upperPairs N :=
  Finset.filter_subset _ _

/-- Bijection between `cliquePairs K` and `K.powersetCard 2`, proving
`(cliquePairs K).card = K.card.choose 2`. -/
lemma card_cliquePairs {N : ℕ} (K : Finset (Fin N)) :
    (cliquePairs K).card = K.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 K]
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpU, hp1, hp2⟩
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpU).2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp1
    · rw [Finset.mem_singleton.mp hx']
      exact hp2
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    have hmem₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    have hmem₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
      rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmem₃ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin N)) := by
      rw [hEq]; exact Finset.mem_insert_self _ _
    have hmem₄ : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin N)) := by
      rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂ hmem₃ hmem₄
    ext
    · rcases hmem₁ with h1 | h1
      · exact congrArg Fin.val h1
      · rcases hmem₃ with h3 | h3
        · exact congrArg Fin.val h3.symm
        · exfalso; rw [h1] at hlt₁; rw [h3] at hlt₂; exact lt_asymm hlt₁ hlt₂
    · rcases hmem₂ with h2 | h2
      · rcases hmem₄ with h4 | h4
        · exfalso; rw [h2] at hlt₁; rw [h4] at hlt₂; exact lt_asymm hlt₁ hlt₂
        · exact congrArg Fin.val h4.symm
      · exact congrArg Fin.val h2
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB.2
    have haK : a ∈ K := hB.1 (Finset.mem_insert_self a {b})
    have hbK : b ∈ K := hB.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨(a, b), ?_, rfl⟩
      rw [cliquePairs, Finset.mem_filter, upperPairs, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hlt⟩, haK, hbK⟩
    · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
      rw [cliquePairs, Finset.mem_filter, upperPairs, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hgt⟩, hbK, haK⟩

/-- SimpleGraph on `Fin N` encoded by a subset `E ⊆ upperPairs N`. -/
def graphOfUpper {N : ℕ} (E : Finset (Fin N × Fin N)) : SimpleGraph (Fin N) where
  Adj u v := (u < v ∧ (u, v) ∈ E) ∨ (v < u ∧ (v, u) ∈ E)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl u hlt⟩

lemma isClique_graphOfUpper_imp {N : ℕ} {E : Finset (Fin N × Fin N)} {K : Finset (Fin N)}
    (hK : (graphOfUpper E).IsClique K) :
    cliquePairs K ⊆ E := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpU, hp1, hp2⟩
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpU).2
  have hadj := hK hp1 hp2 (ne_of_lt hlt)
  rcases hadj with ⟨_, hmem⟩ | ⟨hgt, _⟩
  · exact hmem
  · exact (lt_asymm hlt hgt).elim

lemma isClique_compl_graphOfUpper_imp {N : ℕ} {E : Finset (Fin N × Fin N)} {K : Finset (Fin N)}
    (hK : (graphOfUpper E)ᶜ.IsClique K) :
    Disjoint E (cliquePairs K) := by
  rw [Finset.disjoint_left]
  intro p hpE hpC
  rcases Finset.mem_filter.mp hpC with ⟨hpU, hp1, hp2⟩
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpU).2
  have hadj_c := hK hp1 hp2 (ne_of_lt hlt)
  rw [SimpleGraph.compl_adj] at hadj_c
  exact hadj_c.2 (Or.inl ⟨hlt, hpE⟩)

/-- **Erdős 1947 Double-Counting Criterion:** If `2 * N.choose k < 2 ^ k.choose 2`, then
`N < ramseyNum k k`. -/
theorem lt_ramseyNum_of_double_count {N k : ℕ}
    (hcount : 2 * N.choose k < 2 ^ (k.choose 2)) :
    N < ramseyNum k k := by
  classical
  by_contra hge
  have hR : HasRamseyProp k k N := hasRamseyProp_of_ramseyNum_le (by omega)
  let U := upperPairs N
  let Ks : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hKs_card : Ks.card = N.choose k := by
    simp [Ks, Finset.card_powersetCard]
  -- For each `K ∈ Ks`, define the `badRed K` and `badBlue K` subsets of `U.powerset`:
  let badRed (K : Finset (Fin N)) : Finset (Finset (Fin N × Fin N)) :=
    (U \ cliquePairs K).powerset.image (fun F => cliquePairs K ∪ F)
  let badBlue (K : Finset (Fin N)) : Finset (Finset (Fin N × Fin N)) :=
    (U \ cliquePairs K).powerset
  have hcard_sdiff : ∀ K ∈ Ks, (U \ cliquePairs K).card + k.choose 2 = U.card := by
    intro K hK
    have hK_card : K.card = k := (Finset.mem_powersetCard.mp hK).2
    have hsub : cliquePairs K ⊆ U := cliquePairs_subset_upperPairs K
    rw [← hK_card, ← card_cliquePairs K]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hbad_le : ∀ K ∈ Ks,
      (badRed K ∪ badBlue K).card ≤ 2 * 2 ^ (U \ cliquePairs K).card := by
    intro K _
    have h1 : (badRed K).card ≤ 2 ^ (U \ cliquePairs K).card := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_powerset]
    have h2 : (badBlue K).card = 2 ^ (U \ cliquePairs K).card :=
      Finset.card_powerset _
    calc (badRed K ∪ badBlue K).card ≤ (badRed K).card + (badBlue K).card :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ (U \ cliquePairs K).card + 2 ^ (U \ cliquePairs K).card := by omega
      _ = 2 * 2 ^ (U \ cliquePairs K).card := by ring
  -- Every `E ∈ U.powerset` belongs to `Ks.biUnion (fun K => badRed K ∪ badBlue K)`!
  have hcover : U.powerset ⊆ Ks.biUnion (fun K => badRed K ∪ badBlue K) := by
    intro E hE
    have hEU : E ⊆ U := Finset.mem_powerset.mp hE
    rcases hR (graphOfUpper E) with ⟨K, hK⟩ | ⟨K, hK⟩
    · have hK_mem : K ∈ Ks :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK.card_eq⟩
      have hsub : cliquePairs K ⊆ E := isClique_graphOfUpper_imp hK.isClique
      refine Finset.mem_biUnion.mpr ⟨K, hK_mem, Finset.mem_union_left _ ?_⟩
      refine Finset.mem_image.mpr ⟨E \ cliquePairs K, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hEU (Finset.Subset.refl _)
      · exact Finset.union_sdiff_of_subset hsub
    · have hK_mem : K ∈ Ks :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK.card_eq⟩
      have hdisj : Disjoint E (cliquePairs K) := isClique_compl_graphOfUpper_imp hK.isClique
      refine Finset.mem_biUnion.mpr ⟨K, hK_mem, Finset.mem_union_right _ ?_⟩
      rw [Finset.mem_powerset, Finset.subset_sdiff]
      exact ⟨hEU, hdisj⟩
  have htot : 2 ^ U.card ≤ ∑ K ∈ Ks, (badRed K ∪ badBlue K).card := by
    calc 2 ^ U.card = U.powerset.card := (Finset.card_powerset U).symm
      _ ≤ (Ks.biUnion fun K => badRed K ∪ badBlue K).card := Finset.card_le_card hcover
      _ ≤ ∑ K ∈ Ks, (badRed K ∪ badBlue K).card := Finset.card_biUnion_le
  -- Multiply both sides by `2 ^ k.choose 2`:
  have hmul : (2 ^ U.card) * 2 ^ (k.choose 2) ≤ (2 * N.choose k) * 2 ^ U.card := by
    calc (2 ^ U.card) * 2 ^ (k.choose 2)
        ≤ (∑ K ∈ Ks, (badRed K ∪ badBlue K).card) * 2 ^ (k.choose 2) :=
          Nat.mul_le_mul_right _ htot
      _ = ∑ K ∈ Ks, (badRed K ∪ badBlue K).card * 2 ^ (k.choose 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ K ∈ Ks, 2 * 2 ^ U.card := by
          refine Finset.sum_le_sum fun K hK => ?_
          calc (badRed K ∪ badBlue K).card * 2 ^ (k.choose 2)
              ≤ (2 * 2 ^ (U \ cliquePairs K).card) * 2 ^ (k.choose 2) :=
                Nat.mul_le_mul_right _ (hbad_le K hK)
            _ = 2 * (2 ^ (U \ cliquePairs K).card * 2 ^ (k.choose 2)) := by ring
            _ = 2 * 2 ^ ((U \ cliquePairs K).card + k.choose 2) := by rw [← Nat.pow_add]
            _ = 2 * 2 ^ U.card := by rw [hcard_sdiff K hK]
      _ = Ks.card * (2 * 2 ^ U.card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * N.choose k) * 2 ^ U.card := by rw [hKs_card]; ring
  have hpos_U : 0 < 2 ^ U.card := Nat.pos_of_ne_zero (by positivity)
  have hcontra : 2 ^ (k.choose 2) ≤ 2 * N.choose k := by
    have hmul' : 2 ^ U.card * 2 ^ (k.choose 2) ≤ 2 ^ U.card * (2 * N.choose k) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul' hpos_U
  omega

/-- Concrete exponential lower bound: for every `k ≥ 5`, `2 ^ (k / 3) < ramseyNum k k`. -/
theorem two_pow_div_three_lt_ramseyNum {k : ℕ} (hk : 5 ≤ k) :
    2 ^ (k / 3) < ramseyNum k k := by
  apply lt_ramseyNum_of_double_count
  have h1 : (2 ^ (k / 3)).choose k ≤ (2 ^ (k / 3)) ^ k := choose_le_pow _ _
  have h2 : 2 * (2 ^ (k / 3)).choose k ≤ 2 ^ (1 + (k / 3) * k) := by
    calc 2 * (2 ^ (k / 3)).choose k ≤ 2 * (2 ^ (k / 3)) ^ k := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ 1 * 2 ^ ((k / 3) * k) := by rw [pow_one, ← Nat.pow_mul]
      _ = 2 ^ (1 + (k / 3) * k) := (Nat.pow_add 2 1 ((k / 3) * k)).symm
  have hexp_lt : 1 + (k / 3) * k < k.choose 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
    -- Note `2 * ((k * (k - 1)) / 2) = k * (k - 1)` since `k * (k - 1)` is always even!
    have heven : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]; ring
    have hchoose2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Nat.mul_div_cancel' heven
    -- Now `6 * (1 + (k / 3) * k) ≤ 6 + 2 * k * k < 3 * k * (k - 1) = 6 * (k * (k - 1) / 2)` for `k ≥ 5`!
    have h6_lhs : 6 * (1 + (k / 3) * k) ≤ 6 + 2 * (k * k) := by
      have : 3 * (k / 3) * k ≤ k * k := Nat.mul_le_mul_right k hdiv
      linarith
    have hk_sub : k * (k - 1) + k = k * k := by
      cases k with
      | zero => omega
      | succ m => simp; ring
    have hk_sq : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk
    omega
  exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) hexp_lt)

/-- Off-diagonal exponential lower bound: for every `t ≥ 6`, `2 ^ ((t - 1) / 3) ≤ ramseyNum t (t - 1) - 1`. -/
theorem two_pow_le_ramseyNum_sub_one {t : ℕ} (ht : 6 ≤ t) :
    2 ^ ((t - 1) / 3) ≤ ramseyNum t (t - 1) - 1 := by
  have h1 : 2 ^ ((t - 1) / 3) < ramseyNum (t - 1) (t - 1) :=
    two_pow_div_three_lt_ramseyNum (by omega)
  have h2 : ramseyNum (t - 1) (t - 1) ≤ ramseyNum t (t - 1) :=
    ramseyNum_mono (by omega) le_rfl
  omega

end Erdos1015Proofs
