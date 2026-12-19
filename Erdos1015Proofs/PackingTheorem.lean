/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Erdos1015Proofs.RamseyBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Burr–Erdős–Spencer Monochromatic Clique Packing Theorem (`Erdos1015Proofs/PackingTheorem.lean`)

Complete unconditional proof of Erdős Problem #1015 (Burr–Erdős–Spencer 1975, Theorem 1) and all
three variant theorems (`erdos_1015.variants.linear`, `erdos_1015.variants.root`,
`erdos_1015.variants.upper`):

1. **Greedy Pre-Packing & `4^t` Upper Bound:** Any 2-coloured finite vertex set can be greedily
   packed by vertex-disjoint monochromatic `K_t`'s leaving `< R(t, t) ≤ 4^t` uncovered vertices.
2. **Extremal Lower Bound (`answerAux_le_fAux`):** Joining an `(R(t-1, t) - 1)`-vertex coloring
   with no red `K_{t-1}` and no blue `K_t` completely in red to an all-blue `(n - (R(t, t-1) - 1))`
   clique prevents every red `K_t` and forces every blue `K_t` into the blue part, leaving at
   least `R(t, t-1) - 1 + (n - (R(t, t-1) - 1)) % t` vertices uncovered for all
   `n ≥ R(t, t-1) - 1`.
3. **Reservoir Absorption Upper Bound (`canLeaveAux_answerAux_eventually`):** For `t ≥ 3` and
   `n ≥ R(L, L)` with `L = t * (R(t, t) * t * t + 1)`, extracting a monochromatic `L`-reservoir
   `B₀`, greedily packing `V \ B₀` down to `< R(t, t)` leftovers `W₀`, and iteratively absorbing
   `t` vertices at a time while `W.card ≥ R(t, t-1) - 1 + t` leaves `≤ R(t, t-1) - 1 + t - 1`
   uncovered vertices, which by mod-`t` congruence is automatically `≤ answerAux t n`.
4. **Exponential Disproofs of Linear and `t`-th Root Growth:** Combining `answerAux_le_fAux` with
   `two_pow_le_ramseyNum_sub_one` refutes both `f(t, n) ≤ C t` and `f(t, n)^{1/t} → 1`.
-/

@[expose] public section

namespace Erdos1015Proofs

open Filter SimpleGraph

/-! ## Core Packing Predicate & Mirror Definitions -/

/-- A pairwise-disjoint family `P` of `t`-cliques, each monochromatic in either `G` or `Gᶜ`. -/
def IsMonoPacking {V : Type*} (G : SimpleGraph V) (t : ℕ) (P : Finset (Finset V)) : Prop :=
  (P : Set (Finset V)).PairwiseDisjoint id ∧
  ∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K

/-- Exact mirror of `Erdos1015.CanLeave`. -/
def CanLeaveAux (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/-- Exact mirror of `Erdos1015.f`. -/
noncomputable def fAux (t n : ℕ) : ℕ :=
  sInf {b | CanLeaveAux t n b}

/-- Exact mirror of `Erdos1015.erdos_1015.answer`. -/
noncomputable def answerAux (t n : ℕ) : ℕ :=
  ramseyNum t (t - 1) - 1 + (n - (ramseyNum t (t - 1) - 1)) % t

lemma canLeaveAux_self (t n : ℕ) : CanLeaveAux t n n := by
  intro G
  exact ⟨∅, by simp, by simp, by simp⟩

lemma canLeaveAux_fAux (t n : ℕ) : CanLeaveAux t n (fAux t n) := by
  unfold fAux
  exact Nat.sInf_mem (s := {b | CanLeaveAux t n b}) ⟨n, canLeaveAux_self t n⟩

lemma fAux_le_of_canLeaveAux {t n b : ℕ} (h : CanLeaveAux t n b) : fAux t n ≤ b :=
  Nat.sInf_le h

lemma le_fAux_of_forall {t n b : ℕ} (h : ∀ b', CanLeaveAux t n b' → b ≤ b') :
    b ≤ fAux t n :=
  h (fAux t n) (canLeaveAux_fAux t n)

/-! ## Algebra of Disjoint Monochromatic Clique Packings -/

lemma isMonoPacking_empty {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    IsMonoPacking G t ∅ :=
  ⟨by simp, by simp⟩

lemma isMonoPacking_singleton {V : Type*} (G : SimpleGraph V) {t : ℕ} {K : Finset V}
    (hK : G.IsNClique t K ∨ Gᶜ.IsNClique t K) :
    IsMonoPacking G t {K} :=
  ⟨by simp, fun L hL => by
    rw [Finset.mem_singleton.mp hL]; exact hK⟩

lemma isMonoPacking_symm {V : Type*} {G : SimpleGraph V} {t : ℕ} {P : Finset (Finset V)}
    (hP : IsMonoPacking Gᶜ t P) :
    IsMonoPacking G t P := by
  refine ⟨hP.1, fun K hK => ?_⟩
  rcases hP.2 K hK with h | h
  · exact Or.inr h
  · rw [compl_compl] at h
    exact Or.inl h

lemma card_of_mem_isMonoPacking {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {P : Finset (Finset V)} (hP : IsMonoPacking G t P) {K : Finset V} (hK : K ∈ P) :
    K.card = t := by
  rcases hP.2 K hK with h | h <;> exact h.card_eq

lemma card_biUnion_of_isMonoPacking {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    {P : Finset (Finset V)} (hP : IsMonoPacking G t P) :
    (P.biUnion id).card = P.card * t := by
  rw [Finset.card_biUnion hP.1]
  calc ∑ K ∈ P, K.card = ∑ _K ∈ P, t :=
        Finset.sum_congr rfl fun K hK => card_of_mem_isMonoPacking hP hK
    _ = P.card * t := by rw [Finset.sum_const, smul_eq_mul]

lemma isMonoPacking_union {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    {P₁ P₂ : Finset (Finset V)} (hP₁ : IsMonoPacking G t P₁) (hP₂ : IsMonoPacking G t P₂)
    (hdisj : Disjoint (P₁.biUnion id) (P₂.biUnion id)) :
    IsMonoPacking G t (P₁ ∪ P₂) := by
  refine ⟨?_, fun K hK => ?_⟩
  · intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_union] at hA hB
    rcases hA with hA₁ | hA₂ <;> rcases hB with hB₁ | hB₂
    · exact hP₁.1 hA₁ hB₁ hAB
    · exact hdisj.mono (Finset.subset_biUnion_of_mem id hA₁)
        (Finset.subset_biUnion_of_mem id hB₂)
    · exact (hdisj.mono (Finset.subset_biUnion_of_mem id hB₁)
        (Finset.subset_biUnion_of_mem id hA₂)).symm
    · exact hP₂.1 hA₂ hB₂ hAB
  · rcases Finset.mem_union.mp hK with h₁ | h₂
    · exact hP₁.2 K h₁
    · exact hP₂.2 K h₂

/-! ## Greedy Pre-Packing and the Universal `4^t` Upper Bound -/

/-- Greedily extract vertex-disjoint monochromatic `t`-cliques from any finite subset `S` until
fewer than `ramseyNum t t` vertices remain. -/
lemma exists_greedy_packing {V : Type*} [DecidableEq V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) (S : Finset V) :
    ∃ (P : Finset (Finset V)) (W : Finset V),
      IsMonoPacking G t P ∧
      Disjoint (P.biUnion id) W ∧
      P.biUnion id ∪ W = S ∧
      W.card < ramseyNum t t := by
  suffices hrec : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      ∃ (P : Finset (Finset V)) (W : Finset V),
        IsMonoPacking G t P ∧
        Disjoint (P.biUnion id) W ∧
        P.biUnion id ∪ W = S ∧
        W.card < ramseyNum t t from hrec S.card S rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hSk
    by_cases hex : ∃ K : Finset V, K ⊆ S ∧ (G.IsNClique t K ∨ Gᶜ.IsNClique t K)
    · obtain ⟨K, hKS, hK⟩ := hex
      have hK_card : K.card = t := by rcases hK with h | h <;> exact h.card_eq
      have hsum : (S \ K).card + K.card = S.card := Finset.card_sdiff_add_card_eq_card hKS
      have hlt : (S \ K).card < k := by omega
      obtain ⟨P', W', hP', hPW', hcov', hW'_lt⟩ := ih (S \ K).card hlt (S \ K) rfl
      have hP'_sub : P'.biUnion id ⊆ S \ K := by
        rw [← hcov']; exact Finset.subset_union_left
      have hW'_sub : W' ⊆ S \ K := by
        rw [← hcov']; exact Finset.subset_union_right
      have hdisj_KP' : Disjoint (({K} : Finset (Finset V)).biUnion id) (P'.biUnion id) := by
        simp only [Finset.singleton_biUnion, id_eq]
        exact Disjoint.mono_right hP'_sub disjoint_sdiff_self_right
      have hdisj_KW' : Disjoint K W' :=
        Disjoint.mono_right hW'_sub disjoint_sdiff_self_right
      refine ⟨{K} ∪ P', W', isMonoPacking_union (isMonoPacking_singleton G hK) hP' hdisj_KP',
        ?_, ?_, hW'_lt⟩
      · rw [Finset.union_biUnion, Finset.singleton_biUnion, id_eq, Finset.disjoint_union_left]
        exact ⟨hdisj_KW', hPW'⟩
      · rw [Finset.union_biUnion, Finset.singleton_biUnion, id_eq, Finset.union_assoc,
          hcov', Finset.union_sdiff_of_subset hKS]
    · refine ⟨∅, S, isMonoPacking_empty G t, by simp, by simp, ?_⟩
      by_contra hge
      have hle : ramseyNum t t ≤ S.card := by omega
      rcases exists_clique_of_ramseyNum_le G hle with ⟨K, hKS, hK⟩ | ⟨K, hKS, hK⟩
      · exact hex ⟨K, hKS, Or.inl hK⟩
      · exact hex ⟨K, hKS, Or.inr hK⟩

/-- For every `t ≥ 1` and EVERY `n : ℕ`, `fAux t n ≤ 4 ^ t`. -/
theorem fAux_le_four_pow {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    fAux t n ≤ 4 ^ t := by
  apply fAux_le_of_canLeaveAux
  intro G
  obtain ⟨P, W, hP, hPW, hcov, hW_lt⟩ :=
    exists_greedy_packing G ht (Finset.univ : Finset (Fin n))
  have hsum : (P.biUnion id).card + W.card = n := by
    have h1 := Finset.card_union_of_disjoint hPW
    rw [hcov, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hR : ramseyNum t t ≤ 4 ^ t := ramseyNum_diag_le_four_pow ht
  exact ⟨P, hP.1, hP.2, by omega⟩

/-- Proof of `erdos_1015.variants.upper`. -/
theorem variants_upper_aux :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (fAux t n : ℝ) ≤ C * 4 ^ t := by
  refine ⟨1, fun t ht => Filter.Eventually.of_forall fun n => ?_⟩
  rw [one_mul]
  exact_mod_cast fAux_le_four_pow ht n

/-! ## Extremal Lower Bound (`answerAux t n ≤ fAux t n`) -/

/-- Embedding of `Fin m` as the first `m` vertices of `Fin n` (`m ≤ n`). -/
def embFirst {m n : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  inj' := by
    intro i j h
    dsimp at h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)

/-- Burr–Erdős–Spencer extremal graph on `Fin n`: `C₀` on `{0, ..., m - 1}`, an independent
(all-blue) set on `{m, ..., n - 1}`, and all cross-edges between the two parts present (red). -/
def extremalGraph {m : ℕ} (C₀ : SimpleGraph (Fin m)) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    if hu : u.val < m then
      if hv : v.val < m then C₀.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else True
    else
      if v.val < m then True else False
  symm := ⟨by
    intro u v h
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact h.symm
    · simp only [hv, hu, ↓reduceDIte, ↓reduceIte]
    · simp only [hv, hu, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte, ↓reduceIte] at h⟩
  loopless := ⟨by
    intro u h
    by_cases hu : u.val < m
    · simp only [hu, ↓reduceDIte] at h
      exact C₀.loopless.irrefl ⟨u.val, hu⟩ h
    · simp only [hu, ↓reduceDIte, ↓reduceIte] at h⟩

lemma extremalGraph_adj_embFirst {m n : ℕ} (hmn : m ≤ n) (C₀ : SimpleGraph (Fin m))
    (i j : Fin m) :
    (extremalGraph C₀ n).Adj (embFirst hmn i) (embFirst hmn j) ↔ C₀.Adj i j := by
  dsimp [extremalGraph, embFirst]
  simp only [i.isLt, j.isLt, ↓reduceIte]

/-- Pull back a subset `S : Finset (Fin n)` supported on `{v | v.val < m}` to `Finset (Fin m)`. -/
def preimageFirst {m n : ℕ} (hmn : m ≤ n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun i => embFirst hmn i ∈ S

lemma map_preimageFirst {m n : ℕ} (hmn : m ≤ n) {S : Finset (Fin n)}
    (hS : ∀ v ∈ S, v.val < m) :
    (preimageFirst hmn S).map (embFirst hmn) = S := by
  ext v
  simp only [Finset.mem_map, preimageFirst, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hv
    refine ⟨⟨v.val, hS v hv⟩, ?_, ?_⟩
    · have hEq : embFirst hmn ⟨v.val, hS v hv⟩ = v := Fin.ext rfl
      rw [hEq]; exact hv
    · exact Fin.ext rfl

lemma card_preimageFirst {m n : ℕ} (hmn : m ≤ n) {S : Finset (Fin n)}
    (hS : ∀ v ∈ S, v.val < m) :
    (preimageFirst hmn S).card = S.card := by
  rw [← Finset.card_map (embFirst hmn), map_preimageFirst hmn hS]

lemma extremalGraph_no_red_clique {t m n : ℕ} (ht : 3 ≤ t) (hmn : m ≤ n)
    (C₀ : SimpleGraph (Fin m))
    (hC₀_red : ∀ L : Finset (Fin m), ¬ C₀.IsNClique (t - 1) L)
    (K : Finset (Fin n)) :
    ¬ (extremalGraph C₀ n).IsNClique t K := by
  intro hK
  let K_A := K.filter fun v => v.val < m
  let K_B := K.filter fun v => ¬ v.val < m
  have hKB_le : K_B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra huv
    have huK : u ∈ K := (Finset.mem_filter.mp hu).1
    have hvK : v ∈ K := (Finset.mem_filter.mp hv).1
    have hu_ge : ¬ u.val < m := (Finset.mem_filter.mp hu).2
    have hv_ge : ¬ v.val < m := (Finset.mem_filter.mp hv).2
    have hadj : (extremalGraph C₀ n).Adj u v := hK.isClique huK hvK huv
    dsimp [extremalGraph] at hadj
    simp only [hu_ge, hv_ge, ↓reduceDIte, ↓reduceIte] at hadj
  have hsum : K_A.card + K_B.card = t := by
    rw [← hK.card_eq]
    exact Finset.card_filter_add_card_filter_not (s := K) (p := fun v => v.val < m)
  have hKA_ge : t - 1 ≤ K_A.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hKA_ge
  have hS_lt : ∀ v ∈ S, v.val < m := fun v hv => (Finset.mem_filter.mp (hS_sub hv)).2
  have hS_K : S ⊆ K := fun v hv => (Finset.mem_filter.mp (hS_sub hv)).1
  let L := preimageFirst hmn S
  have hL_clique : C₀.IsNClique (t - 1) L := by
    rw [isNClique_iff]
    refine ⟨?_, by rw [card_preimageFirst hmn hS_lt, hS_card]⟩
    intro i hi j hj hij
    have hiS : embFirst hmn i ∈ S := (Finset.mem_filter.mp hi).2
    have hjS : embFirst hmn j ∈ S := (Finset.mem_filter.mp hj).2
    have hne : embFirst hmn i ≠ embFirst hmn j := fun h => hij ((embFirst hmn).injective h)
    have hadj := hK.isClique (hS_K hiS) (hS_K hjS) hne
    exact (extremalGraph_adj_embFirst hmn C₀ i j).mp hadj
  exact hC₀_red L hL_clique

lemma extremalGraph_blue_clique_subset {t m n : ℕ} (hmn : m ≤ n)
    (C₀ : SimpleGraph (Fin m))
    (hC₀_blue : ∀ L : Finset (Fin m), ¬ C₀ᶜ.IsNClique t L)
    (K : Finset (Fin n)) (hK : (extremalGraph C₀ n)ᶜ.IsNClique t K) :
    K ⊆ Finset.univ.filter (fun v : Fin n => ¬ v.val < m) := by
  by_contra hnot_sub
  have hex_lt : ∃ a ∈ K, a.val < m := by
    by_contra hall
    apply hnot_sub
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    intro hv_lt
    exact hall ⟨v, hv, hv_lt⟩
  obtain ⟨a, haK, ha_lt⟩ := hex_lt
  have hall_lt : ∀ v ∈ K, v.val < m := by
    intro v hvK
    by_contra hv_ge
    have hav : a ≠ v := fun h => hv_ge (h ▸ ha_lt)
    have hadj_c := hK.isClique haK hvK hav
    rw [SimpleGraph.compl_adj] at hadj_c
    apply hadj_c.2
    dsimp [extremalGraph]
    simp only [ha_lt, hv_ge, ↓reduceDIte]
  let L := preimageFirst hmn K
  have hL_clique : C₀ᶜ.IsNClique t L := by
    rw [isNClique_iff]
    refine ⟨?_, by rw [card_preimageFirst hmn hall_lt, hK.card_eq]⟩
    intro i hi j hj hij
    have hiK : embFirst hmn i ∈ K := (Finset.mem_filter.mp hi).2
    have hjK : embFirst hmn j ∈ K := (Finset.mem_filter.mp hj).2
    have hne : embFirst hmn i ≠ embFirst hmn j := fun h => hij ((embFirst hmn).injective h)
    have hadj_c := hK.isClique hiK hjK hne
    rw [SimpleGraph.compl_adj] at hadj_c ⊢
    exact ⟨hij, fun hadj => hadj_c.2 ((extremalGraph_adj_embFirst hmn C₀ i j).mpr hadj)⟩
  exact hC₀_blue L hL_clique

lemma card_filter_lt_fin {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun v : Fin n => v.val < m)).card = m := by
  let S := Finset.univ.filter (fun v : Fin n => v.val < m)
  have hmap : (Finset.univ : Finset (Fin m)).map (embFirst hmn) = S := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  change S.card = m
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Burr–Erdős–Spencer Lower Bound:** For every `t ≥ 3` and every `n ≥ R(t, t - 1) - 1`,
`answerAux t n ≤ fAux t n`. -/
theorem answerAux_le_fAux {t n : ℕ} (ht : 3 ≤ t)
    (hn : ramseyNum t (t - 1) - 1 ≤ n) :
    answerAux t n ≤ fAux t n := by
  apply le_fAux_of_forall
  intro b hb
  let m := ramseyNum t (t - 1) - 1
  have hmn : m ≤ n := hn
  have hsymm : ramseyNum t (t - 1) = ramseyNum (t - 1) t := ramseyNum_symm t (t - 1)
  have hpos : 1 ≤ ramseyNum (t - 1) t := ramseyNum_pos (by omega) (by omega)
  have hm_lt : m < ramseyNum (t - 1) t := by omega
  have hnotR : ¬ HasRamseyProp (t - 1) t m := fun hR => by
    have := ramseyNum_le_iff.mpr hR; omega
  unfold HasRamseyProp at hnotR
  push Not at hnotR
  obtain ⟨C₀, hC₀_red, hC₀_blue⟩ := hnotR
  obtain ⟨P, hP_disj, hP_clq, hP_rem⟩ := hb (extremalGraph C₀ n)
  have hP : IsMonoPacking (extremalGraph C₀ n) t P := ⟨hP_disj, hP_clq⟩
  let B_set := Finset.univ.filter (fun v : Fin n => ¬ v.val < m)
  have hB_card : B_set.card = n - m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun v : Fin n => v.val < m)
    rw [card_filter_lt_fin hmn, Finset.card_univ, Fintype.card_fin] at hsum
    change m + B_set.card = n at hsum
    omega
  have hsub_B : P.biUnion id ⊆ B_set := by
    rw [Finset.biUnion_subset_iff_forall_subset]
    intro K hK
    rcases hP_clq K hK with hred | hblue
    · exact (extremalGraph_no_red_clique ht hmn C₀ hC₀_red K hred).elim
    · exact extremalGraph_blue_clique_subset hmn C₀ hC₀_blue K hblue
  have hcov_le : P.card * t ≤ n - m := by
    rw [← card_biUnion_of_isMonoPacking hP, ← hB_card]
    exact Finset.card_le_card hsub_B
  -- Write `n - m = t * q + r` with `r = (n - m) % t < t`, proving `P.card ≤ q`:
  let q := (n - m) / t
  let r := (n - m) % t
  have hdiv : t * q + r = n - m := Nat.div_add_mod (n - m) t
  have hr_lt : r < t := Nat.mod_lt (n - m) (by omega)
  have hP_le_q : P.card ≤ q := by
    by_contra hgt
    have hge : q + 1 ≤ P.card := by omega
    have hmul : (q + 1) * t ≤ P.card * t := Nat.mul_le_mul_right t hge
    have hqt : (q + 1) * t = t * q + t := by ring
    omega
  have hPt_le : P.card * t ≤ q * t := Nat.mul_le_mul_right t hP_le_q
  have hqt_eq : q * t + r = n - m := by rw [Nat.mul_comm q t]; exact hdiv
  have hcov_eq : (P.biUnion id).card = P.card * t := card_biUnion_of_isMonoPacking hP
  change m + r ≤ b
  omega

/-! ## Mod-`t` Congruence Reduction -/

/-- Because every valid `t`-clique packing covers a multiple of `t` vertices, leaving at most
`m + t - 1` uncovered vertices automatically leaves at most `m + (n - m) % t` vertices! -/
lemma uncovered_le_answerAux_of_le {t n c : ℕ} (ht : 1 ≤ t)
    (hn : ramseyNum t (t - 1) - 1 ≤ n) (hcn : c * t ≤ n)
    (hle : n - c * t ≤ ramseyNum t (t - 1) - 1 + t - 1) :
    n - c * t ≤ answerAux t n := by
  let m := ramseyNum t (t - 1) - 1
  change n - c * t ≤ m + (n - m) % t
  by_cases hlt : n - c * t < m
  · omega
  · have hm_le : m ≤ n - c * t := by omega
    let r := n - c * t - m
    have hr_lt : r < t := by omega
    have hnm_eq : n - m = r + t * c := by
      have htc : t * c = c * t := Nat.mul_comm t c
      omega
    have hmod : (n - m) % t = r := by
      rw [hnm_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    omega

/-! ## Reservoir Absorption Upper Bound (`canLeaveAux_answerAux_eventually`) -/

/-- Partition any monochromatic clique `B` with `t ∣ B.card` (`1 ≤ t`) into vertex-disjoint
monochromatic `t`-cliques covering `B` completely. -/
lemma partition_blue_clique_of_dvd {V : Type*} [DecidableEq V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) :
    ∀ k : ℕ, ∀ B : Finset V, B.card = k → Gᶜ.IsClique B → t ∣ B.card →
      ∃ P_B : Finset (Finset V), IsMonoPacking G t P_B ∧ P_B.biUnion id = B := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro B hBk hB_clq hB_dvd
    by_cases hk0 : B.card = 0
    · rw [Finset.card_eq_zero] at hk0
      subst hk0
      exact ⟨∅, isMonoPacking_empty G t, by simp⟩
    · rcases hB_dvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, Nat.mul_zero] at hq
        exact hk0 hq
      have ht_le : t ≤ B.card := by
        calc t = t * 1 := (Nat.mul_one t).symm
          _ ≤ t * q := Nat.mul_le_mul_left t hq_pos
          _ = B.card := hq.symm
      obtain ⟨K, hKB, hK_card⟩ := Finset.exists_subset_card_eq ht_le
      have hK_clq : Gᶜ.IsNClique t K :=
        ⟨hB_clq.subset (Finset.coe_subset.mpr hKB), hK_card⟩
      have hsum : (B \ K).card + K.card = B.card := Finset.card_sdiff_add_card_eq_card hKB
      have hlt : (B \ K).card < k := by omega
      have hdvd' : t ∣ (B \ K).card := by
        refine ⟨q - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      have hclq' : Gᶜ.IsClique (↑(B \ K) : Set V) :=
        hB_clq.subset (Finset.coe_subset.mpr Finset.sdiff_subset)
      obtain ⟨P', hP', hcov'⟩ := ih (B \ K).card hlt (B \ K) rfl hclq' hdvd'
      have hdisj : Disjoint (({K} : Finset (Finset V)).biUnion id) (P'.biUnion id) := by
        rw [Finset.singleton_biUnion, id_eq, hcov']
        exact disjoint_sdiff_self_right
      refine ⟨{K} ∪ P', isMonoPacking_union (isMonoPacking_singleton G (Or.inr hK_clq)) hP' hdisj,
        ?_⟩
      rw [Finset.union_biUnion, Finset.singleton_biUnion, id_eq, hcov',
        Finset.union_sdiff_of_subset hKB]

/-- Classical blue neighbourhood of `w` inside `B` (`Gᶜ.Adj w b`). -/
noncomputable def blueNbrsOf {V : Type*} (G : SimpleGraph V) (B : Finset V) (w : V) : Finset V := by
  classical
  exact B.filter fun b => Gᶜ.Adj w b

lemma mem_blueNbrsOf {V : Type*} {G : SimpleGraph V} {B : Finset V} {w b : V} :
    b ∈ blueNbrsOf G B w ↔ b ∈ B ∧ Gᶜ.Adj w b := by
  classical
  unfold blueNbrsOf
  exact Finset.mem_filter

lemma blueNbrsOf_subset {V : Type*} (G : SimpleGraph V) (B : Finset V) (w : V) :
    blueNbrsOf G B w ⊆ B := by
  intro b hb
  exact (mem_blueNbrsOf.mp hb).1

/-- Extract `S.card` pairwise-disjoint blue `t`-cliques centered at `w ∈ S` (`S.card ≤ t`),
each using `t - 1` blue neighbours of `w` from `B`. -/
lemma extract_rich_stars {V : Type*} [DecidableEq V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) (B : Finset V) (hB_clq : Gᶜ.IsClique B) :
    ∀ S : Finset V, S.card ≤ t → Disjoint S B →
      (∀ w ∈ S, t * (t - 1) ≤ (blueNbrsOf G B w).card) →
      ∃ (P_s : Finset (Finset V)) (U : Finset V),
        IsMonoPacking G t P_s ∧
        U ⊆ B ∧
        U.card = S.card * (t - 1) ∧
        P_s.biUnion id = S ∪ U := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact ⟨∅, ∅, isMonoPacking_empty G t, Finset.empty_subset B, by simp, by simp⟩
  | @insert w S hw ih =>
    intro hcard hdisj hrich
    rw [Finset.card_insert_of_notMem hw] at hcard
    have hS_le : S.card ≤ t := by omega
    have hdisj_S : Disjoint S B :=
      hdisj.mono_left (Finset.subset_insert w S)
    have hrich_S : ∀ u ∈ S, t * (t - 1) ≤ (blueNbrsOf G B u).card :=
      fun u hu => hrich u (Finset.mem_insert_of_mem hu)
    obtain ⟨P', U', hP', hU'_B, hU'_card, hcov'⟩ := ih hS_le hdisj_S hrich_S
    let N_w := blueNbrsOf G B w
    have hNw_card : t * (t - 1) ≤ N_w.card := hrich w (Finset.mem_insert_self w S)
    -- Lower bound `(N_w \ U').card`:
    have hsdiff_inter : (N_w \ U').card + (N_w ∩ U').card = N_w.card :=
      Finset.card_sdiff_add_card_inter N_w U'
    have hinter_le : (N_w ∩ U').card ≤ U'.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hU'_bound : U'.card ≤ (t - 1) * (t - 1) := by
      rw [hU'_card]
      exact Nat.mul_le_mul_right (t - 1) (by omega)
    have hdiff_ge : t - 1 ≤ (N_w \ U').card := by
      have halg : (t - 1) * (t - 1) + (t - 1) = t * (t - 1) := by
        cases t with
        | zero => omega
        | succ d => simp; ring
      omega
    obtain ⟨U_w, hUw_sub, hUw_card⟩ := Finset.exists_subset_card_eq hdiff_ge
    have hUw_Nw : U_w ⊆ N_w := hUw_sub.trans Finset.sdiff_subset
    have hUw_B : U_w ⊆ B := hUw_Nw.trans (blueNbrsOf_subset G B w)
    have hUw_disj_U' : Disjoint U_w U' :=
      Disjoint.mono_left hUw_sub disjoint_sdiff_self_left
    have hw_not_B : w ∉ B :=
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w S)
    have hw_not_Uw : w ∉ U_w := fun h => hw_not_B (hUw_B h)
    have hKw_clq : Gᶜ.IsNClique t (insert w U_w) := by
      have hUw_clq : Gᶜ.IsNClique (t - 1) U_w :=
        ⟨hB_clq.subset (Finset.coe_subset.mpr hUw_B), hUw_card⟩
      have hadj : ∀ b ∈ U_w, Gᶜ.Adj w b :=
        fun b hb => (mem_blueNbrsOf.mp (hUw_Nw hb)).2
      have hKw := hUw_clq.insert hadj
      have ht_eq : t - 1 + 1 = t := by omega
      rwa [ht_eq] at hKw
    have hKw_disj : Disjoint (({insert w U_w} : Finset (Finset V)).biUnion id) (P'.biUnion id) := by
      rw [Finset.singleton_biUnion, id_eq, hcov', Finset.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_union, not_or]
        exact ⟨hw, fun h => hw_not_B (hU'_B h)⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨(hdisj_S.mono_right hUw_B).symm, hUw_disj_U'⟩
    refine ⟨{insert w U_w} ∪ P', U_w ∪ U',
      isMonoPacking_union (isMonoPacking_singleton G (Or.inr hKw_clq)) hP' hKw_disj,
      Finset.union_subset hUw_B hU'_B, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hUw_disj_U', hUw_card, hU'_card,
        Finset.card_insert_of_notMem hw]
      ring
    · rw [Finset.union_biUnion, Finset.singleton_biUnion, id_eq, hcov']
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

/-- State invariant during iterative reservoir absorption on `Fin n`. -/
structure ResState {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (P : Finset (Finset (Fin n))) (W B : Finset (Fin n)) : Prop where
  hP : IsMonoPacking G t P
  hPW : Disjoint (P.biUnion id) W
  hPB : Disjoint (P.biUnion id) B
  hWB : Disjoint W B
  hcover : P.biUnion id ∪ W ∪ B = Finset.univ
  hB_clq : Gᶜ.IsClique B
  hB_dvd : t ∣ B.card
  hbudget : W.card * (t * (t - 1)) + t ≤ B.card

/-- Helper: adding a monochromatic packing `P_add` supported on `S_W ∪ S_B` (`S_W ⊆ W`, `S_B ⊆ B`)
and shifting an optional subset `T_shift ⊆ B \ S_B` into `W` preserves the partition & disjointness
fields of `ResState`. -/
lemma resState_transition {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} (ht : 3 ≤ t)
    {P : Finset (Finset (Fin n))} {W B : Finset (Fin n)}
    (st : ResState G t P W B)
    {P_add : Finset (Finset (Fin n))} {S_W S_B T_shift : Finset (Fin n)}
    (hP_add : IsMonoPacking G t P_add)
    (hSW : S_W ⊆ W) (hSB : S_B ⊆ B) (hT : T_shift ⊆ B \ S_B)
    (hP_cov : P_add.biUnion id = S_W ∪ S_B)
    (hW_new_card : ((W \ S_W) ∪ T_shift).card + t = W.card)
    (hB_loss_dvd : t ∣ (S_B ∪ T_shift).card)
    (hB_loss_le : (S_B ∪ T_shift).card ≤ t * (t - 1)) :
    ResState G t (P ∪ P_add) ((W \ S_W) ∪ T_shift) (B \ (S_B ∪ T_shift)) ∧
    ((W \ S_W) ∪ T_shift).card < W.card := by
  have hT_B : T_shift ⊆ B := hT.trans Finset.sdiff_subset
  have hT_disj_SB : Disjoint T_shift S_B :=
    Disjoint.mono_left hT disjoint_sdiff_self_left
  have hP_disj : Disjoint (P.biUnion id) (P_add.biUnion id) := by
    rw [hP_cov, Finset.disjoint_union_right]
    exact ⟨st.hPW.mono_right hSW, st.hPB.mono_right hSB⟩
  have hP' : IsMonoPacking G t (P ∪ P_add) :=
    isMonoPacking_union st.hP hP_add hP_disj
  have hPW' : Disjoint ((P ∪ P_add).biUnion id) ((W \ S_W) ∪ T_shift) := by
    rw [Finset.union_biUnion, hP_cov, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨st.hPW.mono_right Finset.sdiff_subset, st.hPB.mono_right hT_B⟩, ?_, ?_⟩
    · rw [Finset.disjoint_union_left]
      exact ⟨disjoint_sdiff_self_right,
        (st.hWB.mono Finset.sdiff_subset hSB).symm⟩
    · rw [Finset.disjoint_union_left]
      exact ⟨st.hWB.mono hSW hT_B, hT_disj_SB.symm⟩
  have hPB' : Disjoint ((P ∪ P_add).biUnion id) (B \ (S_B ∪ T_shift)) := by
    rw [Finset.union_biUnion, hP_cov, Finset.disjoint_union_left]
    refine ⟨st.hPB.mono_right Finset.sdiff_subset, ?_⟩
    rw [Finset.disjoint_union_left]
    exact ⟨st.hWB.mono hSW Finset.sdiff_subset,
      disjoint_sdiff_self_right.mono_left Finset.subset_union_left⟩
  have hWB' : Disjoint ((W \ S_W) ∪ T_shift) (B \ (S_B ∪ T_shift)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨st.hWB.mono Finset.sdiff_subset Finset.sdiff_subset,
      disjoint_sdiff_self_right.mono_left Finset.subset_union_right⟩
  have hcover' : (P ∪ P_add).biUnion id ∪ ((W \ S_W) ∪ T_shift) ∪ (B \ (S_B ∪ T_shift)) =
      Finset.univ := by
    rw [Finset.union_biUnion, hP_cov, ← st.hcover]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hxSW : x ∈ S_W → x ∈ W := fun h => hSW h
    have hxSB : x ∈ S_B → x ∈ B := fun h => hSB h
    have hxT : x ∈ T_shift → x ∈ B := fun h => hT_B h
    tauto
  have hB_clq' : Gᶜ.IsClique (↑(B \ (S_B ∪ T_shift)) : Set (Fin n)) :=
    st.hB_clq.subset (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hSBT_sub : S_B ∪ T_shift ⊆ B := Finset.union_subset hSB hT_B
  have hB_card_eq : (B \ (S_B ∪ T_shift)).card + (S_B ∪ T_shift).card = B.card :=
    Finset.card_sdiff_add_card_eq_card hSBT_sub
  have hB_dvd' : t ∣ (B \ (S_B ∪ T_shift)).card := by
    rcases st.hB_dvd with ⟨q₁, hq₁⟩
    rcases hB_loss_dvd with ⟨q₂, hq₂⟩
    have hq₂_le : q₂ ≤ q₁ := by
      by_contra hgt
      have hge : q₁ + 1 ≤ q₂ := by omega
      have hmul : t * (q₁ + 1) ≤ t * q₂ := Nat.mul_le_mul_left t hge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    refine ⟨q₁ - q₂, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hbudget' : ((W \ S_W) ∪ T_shift).card * (t * (t - 1)) + t ≤
      (B \ (S_B ∪ T_shift)).card := by
    have hw_eq : W.card = ((W \ S_W) ∪ T_shift).card + t := hW_new_card.symm
    have h1 : W.card * (t * (t - 1)) =
        ((W \ S_W) ∪ T_shift).card * (t * (t - 1)) + t * (t * (t - 1)) := by
      rw [hw_eq, Nat.add_mul]
    have h2 : t * (t - 1) ≤ t * (t * (t - 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 := st.hbudget
    omega
  exact ⟨⟨hP', hPW', hPB', hWB', hcover', hB_clq', hB_dvd', hbudget'⟩, by omega⟩

/-- **Single Reservoir Absorption Step:** Whenever `ramseyNum t (t - 1) - 1 + t ≤ W.card`, we can
strictly shrink `W.card` by `t` while preserving `ResState`. -/
lemma absorb_step {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} (ht : 3 ≤ t)
    {P : Finset (Finset (Fin n))} {W B : Finset (Fin n)}
    (st : ResState G t P W B)
    (hW_big : ramseyNum t (t - 1) - 1 + t ≤ W.card) :
    ∃ P' W' B', ResState G t P' W' B' ∧ W'.card < W.card := by
  let blueNbrs (w : Fin n) : Finset (Fin n) := blueNbrsOf G B w
  let W_rich := W.filter fun w => t * (t - 1) ≤ (blueNbrs w).card
  let W_poor := W.filter fun w => ¬ t * (t - 1) ≤ (blueNbrs w).card
  have hW_part : W_rich.card + W_poor.card = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) (p := fun w => t * (t - 1) ≤ (blueNbrs w).card)
  have hsymm : ramseyNum t (t - 1) = ramseyNum (t - 1) t := ramseyNum_symm t (t - 1)
  have hR_pos : 1 ≤ ramseyNum (t - 1) t := ramseyNum_pos (by omega) (by omega)
  -- Case 1: `t ≤ W_rich.card`
  by_cases hcase1 : t ≤ W_rich.card
  · obtain ⟨S, hS_rich, hS_card⟩ := Finset.exists_subset_card_eq hcase1
    have hS_W : S ⊆ W := hS_rich.trans (Finset.filter_subset _ W)
    obtain ⟨P_s, U, hP_s, hU_B, hU_card, hcov_s⟩ :=
      extract_rich_stars G (t := t) (by omega) B st.hB_clq S (le_of_eq hS_card)
        (st.hWB.mono_left hS_W)
        (fun w hw => (Finset.mem_filter.mp (hS_rich hw)).2)
    have hW_sub : (W \ S).card + S.card = W.card := Finset.card_sdiff_add_card_eq_card hS_W
    rw [hS_card] at hU_card hW_sub
    obtain ⟨st', hlt⟩ := resState_transition ht st hP_s hS_W hU_B (Finset.empty_subset _)
      hcov_s (by simpa using hW_sub)
      ⟨t - 1, by simpa using hU_card⟩
      (by simp [hU_card])
    exact ⟨_, _, _, st', hlt⟩
  -- Case 2: `1 ≤ W_rich.card` and `W_rich.card < t`
  · by_cases hcase2 : 1 ≤ W_rich.card
    · obtain ⟨w₁, hw₁_rich⟩ := Finset.card_pos.mp (by omega : 0 < W_rich.card)
      have hw₁_W : w₁ ∈ W := (Finset.mem_filter.mp hw₁_rich).1
      have hw₁_deg : t * (t - 1) ≤ (blueNbrs w₁).card := (Finset.mem_filter.mp hw₁_rich).2
      have hWpoor_ge : ramseyNum (t - 1) t ≤ W_poor.card := by omega
      rcases exists_clique_of_ramseyNum_le G hWpoor_ge with
        ⟨X₁, hX₁_poor, hX₁_clq⟩ | ⟨K, hK_poor, hK_clq⟩
      · -- Red `(t - 1)`-clique `X₁ ⊆ W_poor`: find `b₁ ∈ B \ W_poor.biUnion blueNbrs`!
        let badB := W_poor.biUnion blueNbrs
        have hbadB_le : badB.card ≤ W_poor.card * (t * (t - 1)) := by
          calc badB.card ≤ ∑ w ∈ W_poor, (blueNbrs w).card := Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ W_poor, (t * (t - 1)) := by
                refine Finset.sum_le_sum fun w hw => ?_
                have := (Finset.mem_filter.mp hw).2
                omega
            _ = W_poor.card * (t * (t - 1)) := by rw [Finset.sum_const, smul_eq_mul]
        have hbadB_sub : badB ⊆ B := by
          rw [Finset.biUnion_subset_iff_forall_subset]
          exact fun w _ => blueNbrsOf_subset G B w
        have hB_sdiff_pos : 0 < (B \ badB).card := by
          have hs := Finset.card_sdiff_add_card_eq_card hbadB_sub
          have hWp_le : W_poor.card * (t * (t - 1)) ≤ W.card * (t * (t - 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          have hbud := st.hbudget
          omega
        obtain ⟨b₁, hb₁_sdiff⟩ := Finset.card_pos.mp hB_sdiff_pos
        have hb₁_B : b₁ ∈ B := (Finset.mem_sdiff.mp hb₁_sdiff).1
        have hb₁_not_bad : b₁ ∉ badB := (Finset.mem_sdiff.mp hb₁_sdiff).2
        -- `insert b₁ X₁` is a RED `t`-clique!
        have hX₁_W : X₁ ⊆ W := hX₁_poor.trans (Finset.filter_subset _ W)
        have hred_clq : G.IsNClique t (insert b₁ X₁) := by
          have hadj : ∀ x ∈ X₁, G.Adj b₁ x := by
            intro x hx
            have hx_poor : x ∈ W_poor := hX₁_poor hx
            have hx_W : x ∈ W := hX₁_W hx
            have hxb_ne : x ≠ b₁ := fun h => Finset.disjoint_left.mp st.hWB hx_W (h ▸ hb₁_B)
            have hnot_blue : ¬ Gᶜ.Adj x b₁ := by
              intro hblue
              apply hb₁_not_bad
              exact Finset.mem_biUnion.mpr ⟨x, hx_poor, mem_blueNbrsOf.mpr ⟨hb₁_B, hblue⟩⟩
            rw [SimpleGraph.compl_adj, not_and] at hnot_blue
            have hnot_not := hnot_blue hxb_ne
            push Not at hnot_not
            exact hnot_not.symm
          have hclq := hX₁_clq.insert hadj
          have ht_eq : t - 1 + 1 = t := by omega
          rwa [ht_eq] at hclq
        -- Pick `U₁ ⊆ (blueNbrs w₁).erase b₁` of size `t - 1`:
        have herase_ge : t - 1 ≤ ((blueNbrs w₁).erase b₁).card := by
          have h1 : (blueNbrs w₁).card - 1 ≤ ((blueNbrs w₁).erase b₁).card :=
            Finset.pred_card_le_card_erase
          have h2 : 3 * (t - 1) ≤ t * (t - 1) := Nat.mul_le_mul_right (t - 1) ht
          omega
        obtain ⟨U₁, hU₁_sub, hU₁_card⟩ := Finset.exists_subset_card_eq herase_ge
        have hU₁_Nw : U₁ ⊆ blueNbrs w₁ := hU₁_sub.trans (Finset.erase_subset b₁ _)
        have hU₁_B : U₁ ⊆ B := hU₁_Nw.trans (blueNbrsOf_subset G B w₁)
        have hb₁_not_U₁ : b₁ ∉ U₁ := fun h => Finset.notMem_erase b₁ _ (hU₁_sub h)
        have hblue_clq : Gᶜ.IsNClique t (insert w₁ U₁) := by
          have hU₁_clq : Gᶜ.IsNClique (t - 1) U₁ :=
            ⟨st.hB_clq.subset (Finset.coe_subset.mpr hU₁_B), hU₁_card⟩
          have hadj : ∀ u ∈ U₁, Gᶜ.Adj w₁ u :=
            fun u hu => (mem_blueNbrsOf.mp (hU₁_Nw hu)).2
          have hclq := hU₁_clq.insert hadj
          have ht_eq : t - 1 + 1 = t := by omega
          rwa [ht_eq] at hclq
        -- Check disjointness of `insert b₁ X₁` and `insert w₁ U₁`:
        have hw₁_not_X₁ : w₁ ∉ X₁ := by
          intro h
          have h1 := (Finset.mem_filter.mp hw₁_rich).2
          have h2 := (Finset.mem_filter.mp (hX₁_poor h)).2
          exact h2 h1
        have hdisj_pair : Disjoint
            (({insert b₁ X₁} : Finset (Finset (Fin n))).biUnion id)
            (({insert w₁ U₁} : Finset (Finset (Fin n))).biUnion id) := by
          simp only [Finset.singleton_biUnion, id_eq, Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
            rcases Finset.mem_insert.mp hx₂ with hxw | hx₂
          · exact Finset.disjoint_left.mp st.hWB hw₁_W (hxw ▸ hb₁_B)
          · exact hb₁_not_U₁ hx₂
          · subst hxw; exact hw₁_not_X₁ hx₁
          · exact Finset.disjoint_left.mp st.hWB (hX₁_W hx₁) (hU₁_B hx₂)
        let P_add : Finset (Finset (Fin n)) := {insert b₁ X₁} ∪ {insert w₁ U₁}
        have hP_add : IsMonoPacking G t P_add :=
          isMonoPacking_union
            (isMonoPacking_singleton G (Or.inl hred_clq))
            (isMonoPacking_singleton G (Or.inr hblue_clq))
            hdisj_pair
        have hSW_sub : insert w₁ X₁ ⊆ W := Finset.insert_subset_iff.mpr ⟨hw₁_W, hX₁_W⟩
        have hSB_sub : insert b₁ U₁ ⊆ B := Finset.insert_subset_iff.mpr ⟨hb₁_B, hU₁_B⟩
        have hSW_card : (insert w₁ X₁).card = t := by
          rw [Finset.card_insert_of_notMem hw₁_not_X₁, hX₁_clq.card_eq]; omega
        have hSB_card : (insert b₁ U₁).card = t := by
          rw [Finset.card_insert_of_notMem hb₁_not_U₁, hU₁_card]; omega
        have hP_cov : P_add.biUnion id = insert w₁ X₁ ∪ insert b₁ U₁ := by
          simp only [P_add, Finset.union_biUnion, Finset.singleton_biUnion, id_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hW_sub : (W \ insert w₁ X₁).card + (insert w₁ X₁).card = W.card :=
          Finset.card_sdiff_add_card_eq_card hSW_sub
        have ht_le_tt1 : t ≤ t * (t - 1) :=
          Nat.le_mul_of_pos_right t (by omega)
        obtain ⟨st', hlt⟩ := resState_transition ht st hP_add hSW_sub hSB_sub
          (Finset.empty_subset _) hP_cov
          (by simpa [hSW_card] using hW_sub)
          ⟨1, by simpa [Nat.mul_one] using hSB_card⟩
          (by simpa [hSB_card] using ht_le_tt1)
        exact ⟨_, _, _, st', hlt⟩
      · -- Blue `t`-clique `K ⊆ W_poor ⊆ W`!
        have hK_W : K ⊆ W := hK_poor.trans (Finset.filter_subset _ W)
        have hW_sub : (W \ K).card + K.card = W.card := Finset.card_sdiff_add_card_eq_card hK_W
        obtain ⟨st', hlt⟩ := resState_transition ht st
          (isMonoPacking_singleton G (Or.inr hK_clq)) hK_W (Finset.empty_subset B)
          (Finset.empty_subset _) (by simp)
          (by simpa [hK_clq.card_eq] using hW_sub)
          ⟨0, by simp⟩ (by simp)
        exact ⟨_, _, _, st', hlt⟩
    -- Case 3: `W_rich.card = 0`, so every `w ∈ W` has `< t * (t - 1)` blue neighbours in `B`!
    · have hWrich_zero : W_rich.card = 0 := by omega
      have hW_deg_lt : ∀ w ∈ W, (blueNbrs w).card < t * (t - 1) := by
        intro w hw
        by_contra hge
        have hw_mem : w ∈ W_rich := Finset.mem_filter.mpr ⟨hw, not_lt.mp hge⟩
        have : 0 < W_rich.card := Finset.card_pos.mpr ⟨w, hw_mem⟩
        omega
      have hW_ge : ramseyNum (t - 1) t ≤ W.card := by omega
      rcases exists_clique_of_ramseyNum_le G hW_ge with
        ⟨X₁, hX₁_W, hX₁_clq⟩ | ⟨K, hK_W, hK_clq⟩
      · -- First red `(t - 1)`-clique `X₁ ⊆ W`; now extract from `W \ X₁`!
        have hWX₁_sum : (W \ X₁).card + X₁.card = W.card :=
          Finset.card_sdiff_add_card_eq_card hX₁_W
        have hWX₁_ge : ramseyNum (t - 1) t ≤ (W \ X₁).card := by
          have := hX₁_clq.card_eq; omega
        rcases exists_clique_of_ramseyNum_le G hWX₁_ge with
          ⟨X₂, hX₂_sdiff, hX₂_clq⟩ | ⟨K, hK_sdiff, hK_clq⟩
        · -- Two disjoint red `(t - 1)`-cliques `X₁, X₂ ⊆ W`!
          have hX₂_W : X₂ ⊆ W := hX₂_sdiff.trans Finset.sdiff_subset
          have hX₁₂_disj : Disjoint X₁ X₂ :=
            (Disjoint.mono_left hX₂_sdiff disjoint_sdiff_self_left).symm
          let badB := W.biUnion blueNbrs
          have hbadB_le : badB.card ≤ W.card * (t * (t - 1)) := by
            calc badB.card ≤ ∑ w ∈ W, (blueNbrs w).card := Finset.card_biUnion_le
              _ ≤ ∑ _w ∈ W, (t * (t - 1)) :=
                  Finset.sum_le_sum fun w hw => le_of_lt (hW_deg_lt w hw)
              _ = W.card * (t * (t - 1)) := by rw [Finset.sum_const, smul_eq_mul]
          have hbadB_sub : badB ⊆ B := by
            rw [Finset.biUnion_subset_iff_forall_subset]
            exact fun w _ => blueNbrsOf_subset G B w
          have hgood_ge : t ≤ (B \ badB).card := by
            have hs := Finset.card_sdiff_add_card_eq_card hbadB_sub
            have hbud := st.hbudget
            omega
          obtain ⟨T, hT_good, hT_card⟩ := Finset.exists_subset_card_eq hgood_ge
          have hT_B : T ⊆ B := hT_good.trans Finset.sdiff_subset
          have hT_all_red : ∀ b ∈ T, ∀ w ∈ W, G.Adj b w := by
            intro b hb w hw
            have hb_B : b ∈ B := hT_B hb
            have hb_not_bad : b ∉ badB := (Finset.mem_sdiff.mp (hT_good hb)).2
            have hwb_ne : w ≠ b := fun h => Finset.disjoint_left.mp st.hWB hw (h ▸ hb_B)
            have hnot_blue : ¬ Gᶜ.Adj w b := by
              intro hblue
              apply hb_not_bad
              exact Finset.mem_biUnion.mpr ⟨w, hw, mem_blueNbrsOf.mpr ⟨hb_B, hblue⟩⟩
            rw [SimpleGraph.compl_adj, not_and] at hnot_blue
            have hnot_not := hnot_blue hwb_ne
            push Not at hnot_not
            exact hnot_not.symm
          -- Pick two distinct vertices `b₁ ≠ b₂` from `T` (`T.card = t ≥ 3 ≥ 2`):
          obtain ⟨b₁, hb₁_T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hTerase1_card : (T.erase b₁).card = t - 1 := by
            rw [Finset.card_erase_of_mem hb₁_T, hT_card]
          obtain ⟨b₂, hb₂_erase⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase b₁).card)
          have hb₂_ne_b₁ : b₂ ≠ b₁ := Finset.ne_of_mem_erase hb₂_erase
          have hb₂_T : b₂ ∈ T := Finset.mem_of_mem_erase hb₂_erase
          let T_shift := (T.erase b₁).erase b₂
          have hTshift_card : T_shift.card = t - 2 := by
            rw [Finset.card_erase_of_mem hb₂_erase, hTerase1_card]; omega
          have hred₁ : G.IsNClique t (insert b₁ X₁) := by
            have hclq := hX₁_clq.insert fun x hx => hT_all_red b₁ hb₁_T x (hX₁_W hx)
            have ht_eq : t - 1 + 1 = t := by omega
            rwa [ht_eq] at hclq
          have hred₂ : G.IsNClique t (insert b₂ X₂) := by
            have hclq := hX₂_clq.insert fun x hx => hT_all_red b₂ hb₂_T x (hX₂_W hx)
            have ht_eq : t - 1 + 1 = t := by omega
            rwa [ht_eq] at hclq
          have hdisj_pair : Disjoint
              (({insert b₁ X₁} : Finset (Finset (Fin n))).biUnion id)
              (({insert b₂ X₂} : Finset (Finset (Fin n))).biUnion id) := by
            simp only [Finset.singleton_biUnion, id_eq, Finset.disjoint_left]
            intro x hx₁ hx₂
            rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
              rcases Finset.mem_insert.mp hx₂ with hxb₂ | hx₂
            · exact hb₂_ne_b₁ hxb₂.symm
            · exact Finset.disjoint_left.mp st.hWB (hX₂_W hx₂) (hT_B hb₁_T)
            · subst hxb₂; exact Finset.disjoint_left.mp st.hWB (hX₁_W hx₁) (hT_B hb₂_T)
            · exact Finset.disjoint_left.mp hX₁₂_disj hx₁ hx₂
          let P_add : Finset (Finset (Fin n)) := {insert b₁ X₁} ∪ {insert b₂ X₂}
          have hP_add : IsMonoPacking G t P_add :=
            isMonoPacking_union
              (isMonoPacking_singleton G (Or.inl hred₁))
              (isMonoPacking_singleton G (Or.inl hred₂))
              hdisj_pair
          let S_W := X₁ ∪ X₂
          let S_B : Finset (Fin n) := {b₁, b₂}
          have hSW_sub : S_W ⊆ W := Finset.union_subset hX₁_W hX₂_W
          have hSB_sub : S_B ⊆ B := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hT_B hb₁_T
            · rw [Finset.mem_singleton.mp hx']
              exact hT_B hb₂_T
          have hT_sub_sdiff : T_shift ⊆ B \ S_B := by
            intro x hx
            have hx_ne₂ : x ≠ b₂ := Finset.ne_of_mem_erase hx
            have hx_er₁ : x ∈ T.erase b₁ := Finset.mem_of_mem_erase hx
            have hx_ne₁ : x ≠ b₁ := Finset.ne_of_mem_erase hx_er₁
            have hx_T : x ∈ T := Finset.mem_of_mem_erase hx_er₁
            rw [Finset.mem_sdiff]
            refine ⟨hT_B hx_T, ?_⟩
            simp only [S_B, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hx_ne₁, hx_ne₂⟩
          have hSBT_eq : S_B ∪ T_shift = T := by
            ext x
            simp only [S_B, T_shift, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ((rfl | rfl) | ⟨_, _, hxT⟩)
              · exact hb₁_T
              · exact hb₂_T
              · exact hxT
            · intro hxT
              by_cases h1 : x = b₁
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : x = b₂
                · exact Or.inl (Or.inr h2)
                · exact Or.inr ⟨h2, h1, hxT⟩
          have hP_cov : P_add.biUnion id = S_W ∪ S_B := by
            simp only [P_add, S_W, S_B, Finset.union_biUnion, Finset.singleton_biUnion, id_eq]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hSW_card : S_W.card = 2 * (t - 1) := by
            rw [Finset.card_union_of_disjoint hX₁₂_disj, hX₁_clq.card_eq, hX₂_clq.card_eq]
            ring
          have hWsdiff_card : (W \ S_W).card + S_W.card = W.card :=
            Finset.card_sdiff_add_card_eq_card hSW_sub
          have hdisj_WT : Disjoint (W \ S_W) T_shift :=
            st.hWB.mono Finset.sdiff_subset (hT_sub_sdiff.trans Finset.sdiff_subset)
          have hW_new_card : ((W \ S_W) ∪ T_shift).card + t = W.card := by
            rw [Finset.card_union_of_disjoint hdisj_WT, hTshift_card]
            omega
          have ht_le_tt1 : t ≤ t * (t - 1) :=
            Nat.le_mul_of_pos_right t (by omega)
          obtain ⟨st', hlt⟩ := resState_transition ht st hP_add hSW_sub hSB_sub hT_sub_sdiff
            hP_cov hW_new_card
            ⟨1, by rw [hSBT_eq, hT_card, Nat.mul_one]⟩
            (by rw [hSBT_eq, hT_card]; exact ht_le_tt1)
          exact ⟨_, _, _, st', hlt⟩
        · -- Blue `t`-clique `K ⊆ W \ X₁ ⊆ W`!
          have hK_W : K ⊆ W := hK_sdiff.trans Finset.sdiff_subset
          have hW_sub : (W \ K).card + K.card = W.card := Finset.card_sdiff_add_card_eq_card hK_W
          obtain ⟨st', hlt⟩ := resState_transition ht st
            (isMonoPacking_singleton G (Or.inr hK_clq)) hK_W (Finset.empty_subset B)
            (Finset.empty_subset _) (by simp)
            (by simpa [hK_clq.card_eq] using hW_sub)
            ⟨0, by simp⟩ (by simp)
          exact ⟨_, _, _, st', hlt⟩
      · -- Blue `t`-clique `K ⊆ W`!
        have hW_sub : (W \ K).card + K.card = W.card := Finset.card_sdiff_add_card_eq_card hK_W
        obtain ⟨st', hlt⟩ := resState_transition ht st
          (isMonoPacking_singleton G (Or.inr hK_clq)) hK_W (Finset.empty_subset B)
          (Finset.empty_subset _) (by simp)
          (by simpa [hK_clq.card_eq] using hW_sub)
          ⟨0, by simp⟩ (by simp)
        exact ⟨_, _, _, st', hlt⟩

/-- Iterate `absorb_step` by strong induction on `W.card` until
`W.card ≤ ramseyNum t (t - 1) - 1 + t - 1`. -/
lemma absorb_loop {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} (ht : 3 ≤ t) :
    ∀ k : ℕ, ∀ P W B, W.card = k → ResState G t P W B →
      ∃ P' W' B', ResState G t P' W' B' ∧ W'.card ≤ ramseyNum t (t - 1) - 1 + t - 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P W B hWk st
    by_cases hbig : ramseyNum t (t - 1) - 1 + t ≤ W.card
    · obtain ⟨P₁, W₁, B₁, st₁, hlt⟩ := absorb_step ht st hbig
      exact ih W₁.card (hWk ▸ hlt) P₁ W₁ B₁ rfl st₁
    · exact ⟨P, W, B, st, by omega⟩

/-- Given a blue `L`-reservoir `B₀` (`L = t * (ramseyNum t t * t * t + 1)`) in `G` with
`ramseyNum t (t - 1) - 1 ≤ n`, construct a monochromatic `t`-clique packing leaving at most
`answerAux t n` uncovered vertices. -/
lemma exists_packing_of_blue_reservoir {n : ℕ} (G : SimpleGraph (Fin n)) {t : ℕ} (ht : 3 ≤ t)
    (hn_m : ramseyNum t (t - 1) - 1 ≤ n)
    {B₀ : Finset (Fin n)} (hB₀ : Gᶜ.IsNClique (t * (ramseyNum t t * t * t + 1)) B₀) :
    ∃ P : Finset (Finset (Fin n)),
      IsMonoPacking G t P ∧ n - (P.biUnion id).card ≤ answerAux t n := by
  obtain ⟨P₀, W₀, hP₀, hPW₀, hcov₀, hW₀_lt⟩ :=
    exists_greedy_packing G (t := t) (by omega) (Finset.univ \ B₀)
  have hPB₀ : Disjoint (P₀.biUnion id) B₀ := by
    have hsub : P₀.biUnion id ⊆ Finset.univ \ B₀ := by
      rw [← hcov₀]; exact Finset.subset_union_left
    exact Disjoint.mono_left hsub disjoint_sdiff_self_left
  have hWB₀ : Disjoint W₀ B₀ := by
    have hsub : W₀ ⊆ Finset.univ \ B₀ := by
      rw [← hcov₀]; exact Finset.subset_union_right
    exact Disjoint.mono_left hsub disjoint_sdiff_self_left
  have hcover₀ : P₀.biUnion id ∪ W₀ ∪ B₀ = Finset.univ := by
    rw [hcov₀, Finset.sdiff_union_of_subset (Finset.subset_univ B₀)]
  have hB₀_card : B₀.card = t * (ramseyNum t t * t * t + 1) := hB₀.card_eq
  have hbudget₀ : W₀.card * (t * (t - 1)) + t ≤ B₀.card := by
    rw [hB₀_card]
    have h1 : W₀.card ≤ ramseyNum t t := le_of_lt hW₀_lt
    have h2 : t * (t - 1) ≤ t * (t * t) := by
      refine Nat.mul_le_mul_left t ?_
      calc t - 1 ≤ t := Nat.sub_le t 1
        _ ≤ t * t := Nat.le_mul_of_pos_right t (by omega)
    calc W₀.card * (t * (t - 1)) + t
        ≤ ramseyNum t t * (t * (t * t)) + t :=
          Nat.add_le_add_right (Nat.mul_le_mul h1 h2) t
      _ = t * (ramseyNum t t * t * t + 1) := by ring
  let st₀ : ResState G t P₀ W₀ B₀ :=
    ⟨hP₀, hPW₀, hPB₀, hWB₀, hcover₀, hB₀.isClique, ⟨_, hB₀_card⟩, hbudget₀⟩
  obtain ⟨P₁, W₁, B₁, st₁, hW₁_le⟩ := absorb_loop ht W₀.card P₀ W₀ B₀ rfl st₀
  obtain ⟨P_B, hP_B, hPB_cov⟩ :=
    partition_blue_clique_of_dvd G (t := t) (by omega) B₁.card B₁ rfl st₁.hB_clq st₁.hB_dvd
  have hdisj_P₁B : Disjoint (P₁.biUnion id) (P_B.biUnion id) := by
    rw [hPB_cov]; exact st₁.hPB
  let P_tot := P₁ ∪ P_B
  have hP_tot : IsMonoPacking G t P_tot := isMonoPacking_union st₁.hP hP_B hdisj_P₁B
  have hP_tot_W₁ : Disjoint (P_tot.biUnion id) W₁ := by
    dsimp [P_tot]
    rw [Finset.union_biUnion, hPB_cov, Finset.disjoint_union_left]
    exact ⟨st₁.hPW, st₁.hWB.symm⟩
  have htot_cov : P_tot.biUnion id ∪ W₁ = Finset.univ := by
    dsimp [P_tot]
    rw [Finset.union_biUnion, hPB_cov, ← st₁.hcover]
    ext x; simp only [Finset.mem_union]; tauto
  have hsum : (P_tot.biUnion id).card + W₁.card = n := by
    have hc := Finset.card_union_of_disjoint hP_tot_W₁
    rw [htot_cov, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hPt_eq : (P_tot.biUnion id).card = P_tot.card * t := card_biUnion_of_isMonoPacking hP_tot
  have hrem_le : n - P_tot.card * t ≤ answerAux t n :=
    uncovered_le_answerAux_of_le (by omega) hn_m (by omega) (by omega)
  exact ⟨P_tot, hP_tot, by rw [hPt_eq]; exact hrem_le⟩

/-- **Burr–Erdős–Spencer Theorem 1 (`erdos_1015`):** For every `t ≥ 3` and every sufficiently
large `n`, `fAux t n = answerAux t n`. -/
theorem fAux_eq_answerAux_eventually {t : ℕ} (ht : 3 ≤ t) :
    ∀ᶠ n in atTop, fAux t n = answerAux t n := by
  let L := t * (ramseyNum t t * t * t + 1)
  let N₀ := max (ramseyNum t (t - 1) - 1) (ramseyNum L L)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => le_antisymm ?_ (answerAux_le_fAux ht (le_trans (le_max_left _ _) hn))⟩
  apply fAux_le_of_canLeaveAux
  intro G
  have hn_m : ramseyNum t (t - 1) - 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_R : ramseyNum L L ≤ n := le_trans (le_max_right _ _) hn
  rcases hasRamseyProp_of_ramseyNum_le hn_R G with ⟨B₀, hB₀_red⟩ | ⟨B₀, hB₀_blue⟩
  · -- Red `L`-clique in `G` = blue `L`-clique in `Gᶜ`!
    have hB₀_cc : Gᶜᶜ.IsNClique L B₀ := by
      rwa [compl_compl]
    obtain ⟨P, hP, hrem⟩ := exists_packing_of_blue_reservoir Gᶜ ht hn_m hB₀_cc
    have hP' : IsMonoPacking G t P := isMonoPacking_symm hP
    exact ⟨P, hP'.1, hP'.2, hrem⟩
  · obtain ⟨P, hP, hrem⟩ := exists_packing_of_blue_reservoir G ht hn_m hB₀_blue
    exact ⟨P, hP.1, hP.2, hrem⟩

/-! ## Disproofs of Linear and `t`-th Root Growth (`variants.linear` & `variants.root`) -/

/-- Elementary natural-number bound: for every `k ≥ 9`, `k * (3 * k + 1) < 2 ^ k`. -/
lemma quadratic_lt_two_pow : ∀ r : ℕ, (r + 9) * (3 * (r + 9) + 1) < 2 ^ (r + 9)
  | 0 => by norm_num
  | r + 1 => by
      have ih := quadratic_lt_two_pow r
      have hstep : (r + 1 + 9) * (3 * (r + 1 + 9) + 1) ≤
          2 * ((r + 9) * (3 * (r + 9) + 1)) := by
        linarith [Nat.zero_le (r * r)]
      calc (r + 1 + 9) * (3 * (r + 1 + 9) + 1)
          ≤ 2 * ((r + 9) * (3 * (r + 9) + 1)) := hstep
        _ < 2 * 2 ^ (r + 9) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (r + 1 + 9) := by ring

/-- Proof of `erdos_1015.variants.linear`. -/
theorem variants_linear_aux :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (fAux t n : ℝ) ≤ C * t := by
  rintro ⟨C, hC⟩
  obtain ⟨M₀, hCM₀⟩ := exists_nat_gt C
  let k : ℕ := max 9 M₀
  have hk_ge9 : 9 ≤ k := le_max_left 9 M₀
  have hC_lt_k : C < (k : ℝ) :=
    lt_of_lt_of_le hCM₀ (Nat.cast_le.mpr (le_max_right 9 M₀))
  let t : ℕ := 3 * k + 1
  have ht_ge1 : 1 ≤ t := by omega
  have ht_ge3 : 3 ≤ t := by omega
  have ht_ge6 : 6 ≤ t := by omega
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hC t ht_ge1)
  let n : ℕ := max N₁ (ramseyNum t (t - 1) - 1)
  have hf_ub : (fAux t n : ℝ) ≤ C * (t : ℝ) := hN₁ n (le_max_left _ _)
  have hf_lb_nat : 2 ^ k ≤ fAux t n := by
    have hdiv : (t - 1) / 3 = k := by omega
    calc 2 ^ k = 2 ^ ((t - 1) / 3) := by rw [hdiv]
      _ ≤ ramseyNum t (t - 1) - 1 := two_pow_le_ramseyNum_sub_one ht_ge6
      _ ≤ answerAux t n := Nat.le_add_right _ _
      _ ≤ fAux t n := answerAux_le_fAux ht_ge3 (le_max_right _ _)
  have hf_lb : ((2 ^ k : ℕ) : ℝ) ≤ (fAux t n : ℝ) := Nat.cast_le.mpr hf_lb_nat
  have hquad_nat : k * t < 2 ^ k := by
    have hk_eq : k = (k - 9) + 9 := by omega
    have hq := quadratic_lt_two_pow (k - 9)
    rw [← hk_eq] at hq
    exact hq
  have hquad_real : (k : ℝ) * (t : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hquad_nat
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hCt_lt : C * (t : ℝ) < (k : ℝ) * (t : ℝ) :=
    mul_lt_mul_of_pos_right hC_lt_k ht_pos
  linarith

lemma eleven_tenths_three_halves_lt_two_pow : ∀ r : ℕ,
    (11 / 10 : ℝ) * (3 / 2 : ℝ) ^ (r + 2) < (2 : ℝ) ^ (r + 2)
  | 0 => by norm_num
  | r + 1 => by
      have ih := eleven_tenths_three_halves_lt_two_pow r
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + 2) := by positivity
      calc (11 / 10 : ℝ) * (3 / 2 : ℝ) ^ (r + 1 + 2)
          = (3 / 2 : ℝ) * ((11 / 10 : ℝ) * (3 / 2 : ℝ) ^ (r + 2)) := by ring
        _ < (3 / 2 : ℝ) * (2 : ℝ) ^ (r + 2) := by linarith
        _ < 2 * (2 : ℝ) ^ (r + 2) := by linarith
        _ = (2 : ℝ) ^ (r + 1 + 2) := by ring

/-- Proof of `erdos_1015.variants.root`. -/
theorem variants_root_aux :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (fAux t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε := by
  intro hall
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hall (1 / 10 : ℝ) (by norm_num))
  let q : ℕ := max 2 T₀
  have hq_ge2 : 2 ≤ q := le_max_left 2 T₀
  let t : ℕ := 4 * q + 1
  have ht_geT₀ : T₀ ≤ t := by
    have : T₀ ≤ q := le_max_right 2 T₀
    omega
  have ht_ge3 : 3 ≤ t := by omega
  have ht_ge6 : 6 ≤ t := by omega
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hT₀ t ht_geT₀)
  let n : ℕ := max N₁ (ramseyNum t (t - 1) - 1)
  have hrpow_ub : (fAux t n : ℝ) ^ (1 / (t : ℝ)) ≤ 11 / 10 := by
    have h := hN₁ n (le_max_left _ _)
    linarith
  have hf_ub : (fAux t n : ℝ) ≤ (11 / 10 : ℝ) ^ t := by
    have hbase_nn : (0 : ℝ) ≤ (fAux t n : ℝ) := Nat.cast_nonneg _
    have hrpow_nn : (0 : ℝ) ≤ (fAux t n : ℝ) ^ (1 / (t : ℝ)) :=
      Real.rpow_nonneg hbase_nn _
    have hpow := pow_le_pow_left₀ hrpow_nn hrpow_ub t
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hlhs : ((fAux t n : ℝ) ^ (1 / (t : ℝ))) ^ t = (fAux t n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, one_div_mul_cancel ht_ne, Real.rpow_one]
    rwa [hlhs] at hpow
  have hf_lb_nat : 2 ^ q ≤ fAux t n := by
    have hdiv : q ≤ (t - 1) / 3 := by omega
    calc 2 ^ q ≤ 2 ^ ((t - 1) / 3) := Nat.pow_le_pow_right (by norm_num) hdiv
      _ ≤ ramseyNum t (t - 1) - 1 := two_pow_le_ramseyNum_sub_one ht_ge6
      _ ≤ answerAux t n := Nat.le_add_right _ _
      _ ≤ fAux t n := answerAux_le_fAux ht_ge3 (le_max_right _ _)
  have hf_lb : (2 : ℝ) ^ q ≤ (fAux t n : ℝ) := by
    exact_mod_cast hf_lb_nat
  have hub_pow : (11 / 10 : ℝ) ^ t < (2 : ℝ) ^ q := by
    have ht_eq : t = 4 * q + 1 := rfl
    have hq_eq : q = (q - 2) + 2 := by omega
    have h4 : (11 / 10 : ℝ) ^ 4 ≤ 3 / 2 := by norm_num
    have h4q : ((11 / 10 : ℝ) ^ 4) ^ q ≤ (3 / 2 : ℝ) ^ q :=
      pow_le_pow_left₀ (by positivity) h4 q
    calc (11 / 10 : ℝ) ^ t
        = (11 / 10 : ℝ) * ((11 / 10 : ℝ) ^ 4) ^ q := by
          rw [ht_eq, pow_add, pow_one, pow_mul]; ring
      _ ≤ (11 / 10 : ℝ) * (3 / 2 : ℝ) ^ q := by linarith
      _ < (2 : ℝ) ^ q := by
          rw [hq_eq]
          exact eleven_tenths_three_halves_lt_two_pow (q - 2)
  linarith

end Erdos1015Proofs
