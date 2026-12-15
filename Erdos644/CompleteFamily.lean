module

public import Erdos644.Basic
public import Erdos644.Monotonicity
public import Erdos644.FourCover
public import Erdos644.RefuteCert
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Infinite Complete `(7, 2)`-Hypergraph Family `K_{7m+2}^{(4m+1)}` (`Theorem 1`) and Exact Values

We prove:
1. `complete_four_m_add_one_has_prop_seven_two`: For every `m ≥ 1`, every subfamily of at most `7`
   edges of `completeHypergraph (7 * m + 2) (4 * m + 1)` admits a `2`-element transversal.
2. `three_m_add_two_le_f_four_m_add_one`: For every `m ≥ 1`, `3 * m + 2 ≤ f (4 * m + 1) 7`.
3. Exact values:
   - `f_one_eq_two`: `f 1 r = 2` for all `r ≥ 3`;
   - `f_two_seven_eq_two`: `f 2 7 = 2`;
   - `f_three_seven_eq_three`: `f 3 7 = 3`;
   - `f_two_five_eq_three`: `f 2 5 = 3` (clarifying the `k ≥ 3` domain of `⌊5k/4⌋` in `[EFKT92]`);
   - `f_five_seven_eq_five`: `f 5 7 = 5` (new exact determination).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos644

/-! ## Computable Bitmask Bridge on `Fin 128` (Pure-Kernel `decide` Before `Classical`) -/

private def pop7 (m : Fin 128) : Nat :=
  ((m.val >>> 0) &&& 1) + ((m.val >>> 1) &&& 1) + ((m.val >>> 2) &&& 1) + ((m.val >>> 3) &&& 1) +
  ((m.val >>> 4) &&& 1) + ((m.val >>> 5) &&& 1) + ((m.val >>> 6) &&& 1)

private def idxOfMask : Nat → Nat
  | 7 => 0 | 11 => 1 | 13 => 2 | 14 => 3 | 19 => 4 | 21 => 5 | 22 => 6
  | 25 => 7 | 26 => 8 | 28 => 9 | 35 => 10 | 37 => 11 | 38 => 12 | 41 => 13
  | 42 => 14 | 44 => 15 | 49 => 16 | 50 => 17 | 52 => 18 | 56 => 19 | 67 => 20
  | 69 => 21 | 70 => 22 | 73 => 23 | 74 => 24 | 76 => 25 | 81 => 26 | 82 => 27
  | 84 => 28 | 88 => 29 | 97 => 30 | 98 => 31 | 100 => 32 | 104 => 33
  | _ => 34

private theorem idxOfMask_fin128 :
    ∀ m : Fin 128, pop7 m = 3 → (m.val &&& 15) ≠ 0 →
      idxOfMask m.val < 34 ∧ tripleMask (idxOfMask m.val) = m.val := by
  decide

private theorem idxOfMask_right_inv :
    ∀ j : Fin 34, tripleMask j.val < 128 ∧ idxOfMask (tripleMask j.val) = j.val := by
  decide

private theorem bit_eq_one_imp_testBit :
    ∀ m : Fin 128, ∀ b : Fin 7, ((m.val >>> b.val) &&& 1) = 1 → m.val.testBit b.val = true := by
  decide

private theorem bit_and_ne_zero_fin128 (m₁ m₂ : Fin 128) (b : Fin 7)
    (h1 : ((m₁.val >>> b.val) &&& 1) = 1) (h2 : ((m₂.val >>> b.val) &&& 1) = 1) :
    (m₁.val &&& m₂.val) ≠ 0 := by
  intro h0
  have ht1 := bit_eq_one_imp_testBit m₁ b h1
  have ht2 := bit_eq_one_imp_testBit m₂ b h2
  have hand : (m₁.val &&& m₂.val).testBit b.val = (m₁.val.testBit b.val && m₂.val.testBit b.val) :=
    Nat.testBit_and m₁.val m₂.val b.val
  rw [h0, Nat.zero_testBit, ht1, ht2] at hand
  exact Bool.noConfusion hand

private theorem bit_in_low4_fin128 :
    ∀ m : Fin 128, ∀ b : Fin 7, b.val < 4 → ((m.val >>> b.val) &&& 1) = 1 →
      (m.val &&& 15) ≠ 0 := by
  decide

private def maskOfSet7 (S : Finset (Fin 7)) : Fin 128 :=
  ⟨(if (0 : Fin 7) ∈ S then 1 else 0) + (if (1 : Fin 7) ∈ S then 2 else 0) +
   (if (2 : Fin 7) ∈ S then 4 else 0) + (if (3 : Fin 7) ∈ S then 8 else 0) +
   (if (4 : Fin 7) ∈ S then 16 else 0) + (if (5 : Fin 7) ∈ S then 32 else 0) +
   (if (6 : Fin 7) ∈ S then 64 else 0), by
    split_ifs <;> omega⟩

private theorem maskOfSet7_bit_table :
    ∀ (p0 p1 p2 p3 p4 p5 p6 : Bool) (b : Fin 7),
      ((((if p0 then 1 else 0) + (if p1 then 2 else 0) + (if p2 then 4 else 0) +
         (if p3 then 8 else 0) + (if p4 then 16 else 0) + (if p5 then 32 else 0) +
         (if p6 then 64 else 0)) >>> b.val) &&& 1) =
        match b.val with
        | 0 => if p0 then 1 else 0
        | 1 => if p1 then 1 else 0
        | 2 => if p2 then 1 else 0
        | 3 => if p3 then 1 else 0
        | 4 => if p4 then 1 else 0
        | 5 => if p5 then 1 else 0
        | _ => if p6 then 1 else 0 := by
  decide

private theorem maskOfSet7_bit (S : Finset (Fin 7)) (b : Fin 7) :
    (((maskOfSet7 S).val >>> b.val) &&& 1) = if b ∈ S then 1 else 0 := by
  have h := maskOfSet7_bit_table (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S))
    (decide ((2 : Fin 7) ∈ S)) (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S))
    (decide ((5 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) b
  simp only [decide_eq_true_eq, maskOfSet7] at h ⊢
  rw [h]
  rcases b with ⟨_ | _ | _ | _ | _ | _ | _ | n, hb⟩ <;> try rfl
  omega

private theorem pop7_maskOfSet7 (S : Finset (Fin 7)) : pop7 (maskOfSet7 S) = S.card := by
  have hS : S = Finset.univ.filter (fun b : Fin 7 ↦ b ∈ S) := by ext b; simp
  have hcard : S.card = ∑ b : Fin 7, if b ∈ S then 1 else 0 := by
    conv_lhs => rw [hS]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard]
  unfold pop7
  have h0 := maskOfSet7_bit S 0
  have h1 := maskOfSet7_bit S 1
  have h2 := maskOfSet7_bit S 2
  have h3 := maskOfSet7_bit S 3
  have h4 := maskOfSet7_bit S 4
  have h5 := maskOfSet7_bit S 5
  have h6 := maskOfSet7_bit S 6
  dsimp at h0 h1 h2 h3 h4 h5 h6
  simp only [Nat.shiftRight_zero]
  rw [h0, h1, h2, h3, h4, h5, h6]
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  change _ = ∑ b ∈ (Finset.univ : Finset (Fin 7)), if b ∈ S then 1 else 0
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : Fin 7) ∉ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7) ∉ ({3, 4, 5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7) ∉ ({4, 5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
    Finset.sum_singleton]
  omega

open scoped Classical BigOperators

/-- The complete `k`-uniform hypergraph on `n` vertices `Fin n`. -/
def completeHypergraph (n k : ℕ) : Set (Finset (Fin n)) :=
  {e | e.card = k}

theorem completeHypergraph_uniform (n k : ℕ) :
    ∀ e ∈ completeHypergraph n k, e.card = k :=
  fun _ he ↦ he

/-- No set of size at most `n - k` is a transversal of `completeHypergraph n k`. -/
theorem not_hasFiniteTransversal_complete {n k b : ℕ} (hkn : k ≤ n) (hb : b ≤ n - k) :
    ¬ HasFiniteTransversal (completeHypergraph n k) b := by
  rintro ⟨S, hSb, hhit⟩
  have hrem : k ≤ ((Finset.univ : Finset (Fin n)) \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq hrem
  obtain ⟨v, hvS, hve⟩ := hhit e hecard
  exact (Finset.mem_sdiff.mp (hesub hve)).2 hvS

/-- Reindex `Fin 7` so a given `4`-element subset `Q₀` maps onto `{0, 1, 2, 3}`. -/
private theorem exists_perm_four (Q₀ : Finset (Fin 7)) (hQ : Q₀.card = 4) :
    ∃ σ : Fin 7 ≃ Fin 7, ∀ i : Fin 7, i ∈ Q₀ ↔ (σ i).val < 4 := by
  have hL : ((Finset.univ : Finset (Fin 7)) \ Q₀).card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hQ]
  let eQ : (↑Q₀ : Set (Fin 7)) ≃ Fin 4 := Q₀.equivFinOfCardEq hQ
  let eL : (↑((Finset.univ : Finset (Fin 7)) \ Q₀) : Set (Fin 7)) ≃ Fin 3 :=
    ((Finset.univ : Finset (Fin 7)) \ Q₀).equivFinOfCardEq hL
  let toF : Fin 7 → Fin 7 := fun i ↦
    if hi : i ∈ Q₀ then ⟨(eQ ⟨i, hi⟩).val, by omega⟩
    else ⟨4 + (eL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val, by omega⟩
  let invF : Fin 7 → Fin 7 := fun b ↦
    if hb : b.val < 4 then (eQ.symm ⟨b.val, hb⟩).1
    else (eL.symm ⟨b.val - 4, by omega⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro i
    dsimp only [toF, invF]
    split_ifs with hi hlt hlt2
    · simp
    · exfalso; exact hlt (eQ ⟨i, hi⟩).isLt
    · exfalso
      have hge : 4 ≤ (⟨4 + (eL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val,
          by omega⟩ : Fin 7).val := by simp
      omega
    · have heq : (⟨4 + (eL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val - 4,
          by omega⟩ : Fin 3) = eL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ := by
        ext; dsimp; omega
      rw [heq, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invF toF := by
    intro b
    dsimp only [toF, invF]
    by_cases hb : b.val < 4
    · have hmem : (eQ.symm ⟨b.val, hb⟩).1 ∈ Q₀ := (eQ.symm ⟨b.val, hb⟩).2
      rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true hmem)]
      simp
    · have hmemL := (eL.symm ⟨b.val - 4, by omega⟩).2
      have hnotQ : (eL.symm ⟨b.val - 4, by omega⟩).1 ∉ Q₀ := (Finset.mem_sdiff.mp hmemL).2
      rw [dite_eq_right_of_eq_false (eq_false hb), dite_eq_right_of_eq_false (eq_false hnotQ)]
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
      ext; dsimp; omega
  refine ⟨⟨toF, invF, hleft, hright⟩, fun i ↦ ?_⟩
  change i ∈ Q₀ ↔ (toF i).val < 4
  dsimp only [toF]
  split_ifs with hi
  · simp [hi, (eQ ⟨i, hi⟩).isLt]
  · simp only [hi, false_iff]; dsimp; omega

/-- Connect `sumRangeNat 34 g` with `∑ j : Fin 34, g j.val`. -/
private theorem sumRangeNat_eq_sum_fin (g : Nat → Nat) :
    sumRangeNat 34 g = ∑ j : Fin 34, g j.val := by
  have h : ∀ n : Nat, sumRangeNat n g = ∑ j ∈ Finset.range n, g j := by
    intro n
    induction n with
    | zero => simp [sumRangeNat]
    | succ n ih => rw [sumRangeNat, ih, Finset.sum_range_succ]
  rw [h 34, ← Fin.sum_univ_eq_sum_range]

/-- Pad any nonempty `E : Finset α` of size `≤ 7` to a surjection `Fin 7 → α` into `E`. -/
private theorem exists_fin7_cover {α : Type} {E : Finset α} (hne : E.Nonempty) (hle : E.card ≤ 7) :
    ∃ A : Fin 7 → α, (∀ i, A i ∈ E) ∧ (∀ e ∈ E, ∃ i, A i = e) := by
  obtain ⟨e₀, he₀⟩ := hne
  have hlen : E.toList.length ≤ 7 := by simpa [Finset.length_toList] using hle
  let A : Fin 7 → α := fun i ↦ (E.toList[i.val]?).getD e₀
  refine ⟨A, ?_, ?_⟩
  · intro i
    dsimp only [A]
    by_cases hi : i.val < E.toList.length
    · rw [getElem?_pos E.toList i.val hi, Option.getD_some]
      exact Finset.mem_toList.mp (List.getElem_mem hi)
    · rw [getElem?_neg E.toList i.val (by omega), Option.getD_none]
      exact he₀
  · intro e he
    have hmem : e ∈ E.toList := Finset.mem_toList.mpr he
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, by omega⟩, ?_⟩
    dsimp only [A]
    rw [getElem?_pos E.toList idx hidx, Option.getD_some, hget]

/-- **Theorem 1a:** For every `m ≥ 1`, `completeHypergraph (7 * m + 2) (4 * m + 1)` has property
`(7, 2)`. -/
theorem complete_four_m_add_one_has_prop_seven_two (m : ℕ) (hm : 1 ≤ m) :
    ∀ E : Finset (Finset (Fin (7 * m + 2))),
      (↑E : Set (Finset (Fin (7 * m + 2)))) ⊆ completeHypergraph (7 * m + 2) (4 * m + 1) →
      E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset (Fin (7 * m + 2)))) 2 := by
  intro E hEF hEcard
  by_cases hne : E.Nonempty
  · by_contra hno
    obtain ⟨A, hAE, hsurj⟩ := exists_fin7_cover hne hEcard
    have hAcard : ∀ i : Fin 7, (A i).card = 4 * m + 1 := fun i ↦ hEF (hAE i)
    let M : Fin (7 * m + 2) → Finset (Fin 7) :=
      fun v ↦ Finset.univ.filter (fun i : Fin 7 ↦ v ∉ A i)
    have hMint : ∀ u v : Fin (7 * m + 2), (M u ∩ M v).Nonempty := by
      intro u v
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hno
      refine ⟨{u, v}, Finset.card_le_two, ?_⟩
      intro e heE
      obtain ⟨i, rfl⟩ := hsurj e heE
      by_cases hu : u ∈ A i
      · exact ⟨u, by simp, hu⟩
      · have hv : v ∈ A i := by
          by_contra hv'
          have himem : i ∈ M u ∩ M v :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv'⟩⟩
          rw [hemp] at himem
          exact Finset.notMem_empty i himem
        exact ⟨v, by simp, hv⟩
    have hcol : ∀ i : Fin 7,
        (Finset.univ.filter (fun v : Fin (7 * m + 2) ↦ i ∈ M v)).card = 3 * m + 1 := by
      intro i
      have heq : Finset.univ.filter (fun v : Fin (7 * m + 2) ↦ i ∈ M v) =
          (Finset.univ : Finset (Fin (7 * m + 2))) \ A i := by
        ext v; simp [M]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard i]
      omega
    have hge3 : ∀ v : Fin (7 * m + 2), 3 ≤ (M v).card := by
      intro v
      by_contra hlt3
      have h012 : (M v).card = 0 ∨ (M v).card = 1 ∨ (M v).card = 2 := by omega
      have hex2 : ∃ i₁ i₂ : Fin 7, M v ⊆ {i₁, i₂} := by
        rcases h012 with h0 | h1 | h2
        · rw [Finset.card_eq_zero] at h0
          exact ⟨0, 0, by simp [h0]⟩
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          exact ⟨a, a, by simp [ha]⟩
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
          exact ⟨a, b, by simp [hab]⟩
      obtain ⟨i₁, i₂, hsub⟩ := hex2
      let Bad := (Finset.univ.filter (fun u ↦ i₁ ∈ M u)) ∪
        (Finset.univ.filter (fun u ↦ i₂ ∈ M u))
      have hBad : Bad.card < (Finset.univ : Finset (Fin (7 * m + 2))).card := by
        have h1 : Bad.card ≤ (Finset.univ.filter (fun u ↦ i₁ ∈ M u)).card +
            (Finset.univ.filter (fun u ↦ i₂ ∈ M u)).card := Finset.card_union_le _ _
        rw [hcol i₁, hcol i₂] at h1
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hrem : ((Finset.univ : Finset (Fin (7 * m + 2))) \ Bad).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        exact (not_le_of_gt hBad) (Finset.card_le_card he)
      obtain ⟨u, hu⟩ := hrem
      have huBad : u ∉ Bad := (Finset.mem_sdiff.mp hu).2
      obtain ⟨j, hj⟩ := hMint v u
      have hjv : j ∈ {i₁, i₂} := hsub (Finset.mem_inter.mp hj).1
      have hju : j ∈ M u := (Finset.mem_inter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjv
      rcases hjv with rfl | rfl
      · exact huBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩))
      · exact huBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩))
    have hsumM : (∑ v : Fin (7 * m + 2), (M v).card) = 21 * m + 7 := by
      have hcard_eq : ∀ S : Finset (Fin 7), S.card = ∑ i : Fin 7, if i ∈ S then 1 else 0 := by
        intro S
        have hS : S = Finset.univ.filter (fun i : Fin 7 ↦ i ∈ S) := by ext i; simp
        conv_lhs => rw [hS]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [hcard_eq (M _)]
      rw [Finset.sum_comm]
      have hcol_sum : ∀ i : Fin 7,
          (∑ v : Fin (7 * m + 2), if i ∈ M v then 1 else 0) = 3 * m + 1 := by
        intro i
        rw [← hcol i, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp only [hcol_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hsum_exc : (∑ v : Fin (7 * m + 2), ((M v).card - 3)) = 1 := by
      have hadd : (∑ v : Fin (7 * m + 2), ((M v).card - 3)) +
          (∑ _v : Fin (7 * m + 2), 3) = ∑ v : Fin (7 * m + 2), (M v).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have := hge3 v; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsumM] at hadd
      omega
    have hex_v0 : ∃ v₀ : Fin (7 * m + 2), (M v₀).card = 4 ∧
        ∀ v : Fin (7 * m + 2), v ≠ v₀ → (M v).card = 3 := by
      have hpos : ∃ v₀ ∈ (Finset.univ : Finset (Fin (7 * m + 2))), 0 < (M v₀).card - 3 := by
        by_contra hall0
        push Not at hall0
        have hz : (∑ v : Fin (7 * m + 2), ((M v).card - 3)) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hall0 v hv)
        omega
      obtain ⟨v₀, _, hv₀pos⟩ := hpos
      have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin (7 * m + 2)))
        (fun v ↦ (M v).card - 3) (Finset.mem_univ v₀)
      rw [hsum_exc] at herase
      have hrest0 : ∑ v ∈ Finset.univ.erase v₀, ((M v).card - 3) = 0 := by omega
      have hall_rest := Finset.sum_eq_zero_iff.mp hrest0
      refine ⟨v₀, by have := hge3 v₀; omega, fun v hne ↦ ?_⟩
      have h0 := hall_rest v (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
      have := hge3 v; omega
    obtain ⟨v₀, hv₀4, hv_other3⟩ := hex_v0
    obtain ⟨σ, hσ⟩ := exists_perm_four (M v₀) hv₀4
    let U' : Finset (Fin (7 * m + 2)) := Finset.univ.erase v₀
    let S' : Fin (7 * m + 2) → Finset (Fin 7) := fun v ↦ (M v).map σ.toEmbedding
    have hS'_card : ∀ v ∈ U', (S' v).card = 3 := by
      intro v hv
      rw [Finset.card_map, hv_other3 v (Finset.mem_erase.mp hv).1]
    have hS'_low4 : ∀ v ∈ U', ((maskOfSet7 (S' v)).val &&& 15) ≠ 0 := by
      intro v _
      obtain ⟨i, hi⟩ := hMint v v₀
      have hiQ : (σ i).val < 4 := (hσ i).mp (Finset.mem_inter.mp hi).2
      have hiS : σ i ∈ S' v := Finset.mem_map_of_mem σ.toEmbedding (Finset.mem_inter.mp hi).1
      have hbit : (((maskOfSet7 (S' v)).val >>> (σ i).val) &&& 1) = 1 := by
        rw [maskOfSet7_bit, ite_eq_left_iff]; intro h; exact absurd hiS h
      exact bit_in_low4_fin128 (maskOfSet7 (S' v)) (σ i) hiQ hbit
    let idxV : Fin (7 * m + 2) → Nat := fun v ↦ idxOfMask (maskOfSet7 (S' v)).val
    let w : Nat → Nat := fun j ↦ (U'.filter (fun v ↦ idxV v = j)).card
    have hidxV_lt : ∀ v ∈ U', idxV v < 34 ∧ tripleMask (idxV v) = (maskOfSet7 (S' v)).val := by
      intro v hv
      refine idxOfMask_fin128 (maskOfSet7 (S' v)) ?_ (hS'_low4 v hv)
      rw [pop7_maskOfSet7, hS'_card v hv]
    have htot : sumRangeNat 34 w = 7 * m + 1 := by
      rw [sumRangeNat_eq_sum_fin]
      have hpart : (∑ j : Fin 34, (U'.filter (fun v ↦ idxV v = j.val)).card) = U'.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨_, hv, _⟩; exact hv
          · intro hv; exact ⟨⟨idxV v, (hidxV_lt v hv).1⟩, hv, rfl⟩
        · intro j₁ _ j₂ _ hne
          refine Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ hne (Fin.ext (h1.symm.trans h2))
      dsimp only [w]
      rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hdeg_all : ∀ b : Fin 7,
        degRangeNat 34 w b.val = (U'.filter (fun v ↦ b ∈ S' v)).card := by
      intro b
      unfold degRangeNat
      rw [sumRangeNat_eq_sum_fin]
      have hterm : ∀ j : Fin 34,
          hasBit j.val b.val * w j.val =
            (U'.filter (fun v ↦ idxV v = j.val ∧ b ∈ S' v)).card := by
        intro j
        by_cases hbit : hasBit j.val b.val = 1
        · rw [hbit, one_mul]
          dsimp only [w]
          congr 1
          ext v
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hvU, hvj⟩
            refine ⟨hvU, hvj, ?_⟩
            have htm : tripleMask j.val = (maskOfSet7 (S' v)).val :=
              hvj ▸ (hidxV_lt v hvU).2
            have hb1 : (((maskOfSet7 (S' v)).val >>> b.val) &&& 1) = 1 := by
              unfold hasBit at hbit; rw [← htm]; exact hbit
            rw [maskOfSet7_bit] at hb1
            by_contra hnot
            simp only [hnot, ↓reduceIte] at hb1
            omega
          · rintro ⟨hvU, hvj, _⟩; exact ⟨hvU, hvj⟩
        · have hbit0 : hasBit j.val b.val = 0 := by
            unfold hasBit at hbit ⊢
            have hlt2 : ((tripleMask j.val >>> b.val) &&& 1) < 2 :=
              Nat.and_lt_two_pow _ (n := 1) (by decide)
            omega
          rw [hbit0, zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hvU
          rintro ⟨hvj, hbv⟩
          have htm : tripleMask j.val = (maskOfSet7 (S' v)).val :=
            hvj ▸ (hidxV_lt v hvU).2
          have hb1 : hasBit j.val b.val = 1 := by
            unfold hasBit; rw [htm, maskOfSet7_bit]
            simp [hbv]
          omega
      simp_rw [hterm]
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨_, hvU, _, hbv⟩; exact ⟨hvU, hbv⟩
        · rintro ⟨hvU, hbv⟩; exact ⟨⟨idxV v, (hidxV_lt v hvU).1⟩, hvU, rfl, hbv⟩
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ hne (Fin.ext (h1.1.symm.trans h2.1))
    have hU'_deg : ∀ b : Fin 7,
        (U'.filter (fun v ↦ b ∈ S' v)).card = if b.val < 4 then 3 * m else 3 * m + 1 := by
      intro b
      let i := σ.symm b
      have hiff : ∀ v : Fin (7 * m + 2), b ∈ S' v ↔ i ∈ M v := by
        intro v
        simp only [S', Finset.mem_map_equiv]
        rfl
      simp_rw [hiff]
      have htot_i := hcol i
      have hiQ : i ∈ M v₀ ↔ b.val < 4 := by
        have := hσ i
        simpa [i] using this
      by_cases hlt4 : b.val < 4
      · have hmem : i ∈ M v₀ := hiQ.mpr hlt4
        have her : Finset.univ.filter (fun v : Fin (7 * m + 2) ↦ i ∈ M v) =
            insert v₀ (U'.filter (fun v ↦ i ∈ M v)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, U',
            Finset.mem_erase]
          constructor
          · intro hv; by_cases hvv : v = v₀
            · exact Or.inl hvv
            · exact Or.inr ⟨⟨hvv, trivial⟩, hv⟩
          · rintro (rfl | ⟨_, hv⟩); exact hmem; exact hv
        rw [her, Finset.card_insert_of_notMem (by simp [U'])] at htot_i
        simp only [hlt4, ↓reduceIte]
        omega
      · have hnot : i ∉ M v₀ := fun h ↦ hlt4 (hiQ.mp h)
        have her : Finset.univ.filter (fun v : Fin (7 * m + 2) ↦ i ∈ M v) =
            U'.filter (fun v ↦ i ∈ M v) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_erase]
          constructor
          · intro hv; refine ⟨⟨?_, trivial⟩, hv⟩; rintro rfl; exact hnot hv
          · rintro ⟨_, hv⟩; exact hv
        rw [her] at htot_i
        simp only [hlt4, ↓reduceIte]
        exact htot_i
    have hdQ : ∀ b < 4, degRangeNat 34 w b = 3 * m := by
      intro b hb
      have := (hdeg_all ⟨b, by omega⟩).trans (hU'_deg ⟨b, by omega⟩)
      simpa [hb] using this
    have hdL : ∀ b, 4 ≤ b → b < 7 → degRangeNat 34 w b = 3 * m + 1 := by
      intro b hb4 hb7
      have hnot : ¬ b < 4 := by omega
      have := (hdeg_all ⟨b, hb7⟩).trans (hU'_deg ⟨b, hb7⟩)
      simpa [hnot] using this
    have hint : ∀ i < 34, ∀ j < 34, 0 < w i → 0 < w j →
        (tripleMask i &&& tripleMask j) ≠ 0 := by
      intro i _ j _ hwi hwj
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hwi
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp hwj
      obtain ⟨hv₁U, hv₁i⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂U, hv₂j⟩ := Finset.mem_filter.mp hv₂
      obtain ⟨x, hx⟩ := hMint v₁ v₂
      have hx1 : σ x ∈ S' v₁ := Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).1
      have hx2 : σ x ∈ S' v₂ := Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).2
      have hb1 : (((maskOfSet7 (S' v₁)).val >>> (σ x).val) &&& 1) = 1 := by
        rw [maskOfSet7_bit]; simp [hx1]
      have hb2 : (((maskOfSet7 (S' v₂)).val >>> (σ x).val) &&& 1) = 1 := by
        rw [maskOfSet7_bit]; simp [hx2]
      rw [← hv₁i, (hidxV_lt v₁ hv₁U).2, ← hv₂j, (hidxV_lt v₂ hv₂U).2]
      exact bit_and_ne_zero_fin128 (maskOfSet7 (S' v₁)) (maskOfSet7 (S' v₂)) (σ x) hb1 hb2
    exact no_intersecting_triple_weights m hm w htot hdQ hdL hint
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, by simp, fun e he ↦ by simp at he⟩

/-- **Theorem 1b:** For every `m ≥ 1`, `3 * m + 2 ≤ f(4 * m + 1, 7)`. -/
theorem three_m_add_two_le_f_four_m_add_one (m : ℕ) (hm : 1 ≤ m) :
    3 * m + 2 ≤ f (4 * m + 1) 7 := by
  refine le_f_of_witness (by omega) (Fin (7 * m + 2))
    (completeHypergraph (7 * m + 2) (4 * m + 1))
    (completeHypergraph_uniform _ _)
    (complete_four_m_add_one_has_prop_seven_two m hm) ?_
  intro b' hb'
  exact not_hasFiniteTransversal_complete (by omega) (by omega)

/-! ## Bollobás `(k + 2)`-Vertex Complete Hypergraph Lemma and Exact Small-`k` Values -/

/-- When `r < (k + 2).choose 2`, `completeHypergraph (k + 2) k` has property `(r, 2)`. -/
theorem complete_add_two_has_prop {k r : ℕ} (hr : r < (k + 2).choose 2) :
    ∀ E : Finset (Finset (Fin (k + 2))),
      (↑E : Set (Finset (Fin (k + 2)))) ⊆ completeHypergraph (k + 2) k →
      E.card ≤ r →
      HasFiniteTransversal (↑E : Set (Finset (Fin (k + 2)))) 2 := by
  intro E hEF hEcard
  let P2 : Finset (Finset (Fin (k + 2))) :=
    (Finset.univ : Finset (Fin (k + 2))).powersetCard 2
  let Bad : Finset (Finset (Fin (k + 2))) :=
    E.image (fun e ↦ (Finset.univ : Finset (Fin (k + 2))) \ e)
  have hP2card : P2.card = (k + 2).choose 2 := by
    simp [P2, Finset.card_powersetCard, Fintype.card_fin]
  have hBadcard : Bad.card < P2.card := by
    have hle : Bad.card ≤ E.card := Finset.card_image_le
    omega
  have hrem : (P2 \ Bad).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
    exact (not_le_of_gt hBadcard) (Finset.card_le_card he)
  obtain ⟨S, hS⟩ := hrem
  have hSP2 : S ∈ P2 := (Finset.mem_sdiff.mp hS).1
  have hSnotBad : S ∉ Bad := (Finset.mem_sdiff.mp hS).2
  have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hSP2).2
  refine ⟨S, by omega, fun e heE ↦ ?_⟩
  by_contra hmiss
  push Not at hmiss
  have hsub : S ⊆ (Finset.univ : Finset (Fin (k + 2))) \ e := by
    intro v hvS
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hmiss v hvS⟩
  have hec : ((Finset.univ : Finset (Fin (k + 2))) \ e).card = 2 := by
    have hecard : e.card = k := hEF heE
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hecard]
    omega
  have hEq : S = (Finset.univ : Finset (Fin (k + 2))) \ e :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hSnotBad (hEq ▸ Finset.mem_image_of_mem _ heE)

/-- Exact value `f(1, r) = 2` for all `r ≥ 3`. -/
theorem f_one_eq_two {r : ℕ} (hr : 3 ≤ r) : f 1 r = 2 := by
  apply le_antisymm
  · simpa using f_le_of_isValidBound (isValidBound_two_mul 1 r hr)
  · refine le_f_of_witness hr (Fin 2) (completeHypergraph 2 1)
      (completeHypergraph_uniform 2 1) ?_ (fun b' hb' ↦
        not_hasFiniteTransversal_complete (by omega) (by omega))
    intro E hEF _
    refine ⟨Finset.univ, by simp, fun e heE ↦ ?_⟩
    have hpos : 0 < e.card := by
      have hc : e.card = 1 := hEF heE
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_univ v, hv⟩

/-- Exact value `f(2, 7) = 2`. -/
theorem f_two_seven_eq_two : f 2 7 = 2 := by
  apply le_antisymm
  · exact f_le_self_of_seven_le (by omega) (by omega)
  · have h1 : f 1 7 = 2 := f_one_eq_two (by omega)
    have hm : f 1 7 ≤ f 2 7 := f_mono_succ 1 (by omega)
    omega

/-- Exact value `f(3, 7) = 3`. -/
theorem f_three_seven_eq_three : f 3 7 = 3 := by
  apply le_antisymm
  · exact f_le_self_of_seven_le (by omega) (by omega)
  · refine le_f_of_witness (by omega) (Fin 5) (completeHypergraph 5 3)
      (completeHypergraph_uniform 5 3) (complete_add_two_has_prop (by decide)) ?_
    intro b' hb'
    exact not_hasFiniteTransversal_complete (by omega) (by omega)

/-- For `r ≥ 4`, `IsValidBound 2 r 2 3` holds. -/
theorem isValidBound_two_three_of_four_le {r : ℕ} (hr : 4 ≤ r) : IsValidBound 2 r 2 3 := by
  intro V F hu hl
  by_contra hno
  obtain ⟨A₁, h₁, _⟩ := exists_disjoint_of_not_transversal hno (S := ∅) (by simp)
  obtain ⟨A₂, h₂, hd₁₂⟩ :=
    exists_disjoint_of_not_transversal hno (S := A₁) (by rw [hu A₁ h₁]; omega)
  have hc₁ : A₁.card = 2 := hu A₁ h₁
  have hc₂ : A₂.card = 2 := hu A₂ h₂
  obtain ⟨Y₀, Y₁, hY, hy0, hy1⟩ := exists_split_card A₂ (a := 1) (by omega)
  obtain ⟨A₃, h₃, hd₃⟩ := exists_disjoint_of_not_transversal hno (S := A₁ ∪ Y₀)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A₄, h₄, hd₄⟩ := exists_disjoint_of_not_transversal hno (S := A₁ ∪ Y₁)
    ((Finset.card_union_le _ _).trans (by omega))
  let E : Finset (Finset V) := {A₁, A₂, A₃, A₄}
  have hEF : (↑E : Set (Finset V)) ⊆ F := by
    intro e he
    simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hEcard : E.card ≤ r := by
    have h4 : E.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    exact h4.trans hr
  obtain ⟨S, hScard, hhit⟩ := hl E hEF hEcard
  obtain ⟨u, huS, huA₁⟩ := hhit A₁ (by simp [E])
  obtain ⟨w, hwS, hwA₂⟩ := hhit A₂ (by simp [E])
  have hne : u ≠ w := fun h ↦ Finset.disjoint_left.mp hd₁₂ huA₁ (h.symm ▸ hwA₂)
  have hS : S = {u, w} := by
    have hsub : ({u, w} : Finset V) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc : ({u, w} : Finset V).card = 2 := by simp [hne]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rcases Finset.mem_union.mp (hY hwA₂) with hw0 | hw1
  · obtain ⟨z, hzS, hzA₃⟩ := hhit A₃ (by simp [E])
    rw [hS] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl
    · exact Finset.disjoint_left.mp hd₃ (Finset.mem_union_left _ huA₁) hzA₃
    · exact Finset.disjoint_left.mp hd₃ (Finset.mem_union_right _ hw0) hzA₃
  · obtain ⟨z, hzS, hzA₄⟩ := hhit A₄ (by simp [E])
    rw [hS] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl
    · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_left _ huA₁) hzA₄
    · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_right _ hw1) hzA₄

/-- Exact boundary value `f(2, 5) = 3` (showing `k ≥ 3` is required in `[EFKT92]`'s `⌊5k/4⌋`). -/
theorem f_two_five_eq_three : f 2 5 = 3 := by
  apply le_antisymm
  · exact f_le_of_isValidBound (isValidBound_two_three_of_four_le (by omega))
  · refine le_f_of_witness (by omega) (Fin 4) (completeHypergraph 4 2)
      (completeHypergraph_uniform 4 2) (complete_add_two_has_prop (by decide)) ?_
    intro b' hb'
    exact not_hasFiniteTransversal_complete (by omega) (by omega)

/-- **New Exact Value (`Corollary 1`):** `f(5, 7) = 5`. -/
theorem f_five_seven_eq_five : f 5 7 = 5 := by
  apply le_antisymm
  · exact f_le_self_of_seven_le (by omega) (by omega)
  · simpa using three_m_add_two_le_f_four_m_add_one 1 (by omega)

/-- Double-counting threshold for complete `(7, 2)`-hypergraphs: whenever `k ≤ n` and `4 * n < 7 * k`,
every at most `7` edges of `K_n^{(k)}` admit a `2`-element transversal. -/
theorem complete_has_prop_seven_two_of_four_mul_lt {n k : ℕ} (hkn : k ≤ n) (h47 : 4 * n < 7 * k) :
    ∀ E : Finset (Finset (Fin n)),
      (↑E : Set (Finset (Fin n))) ⊆ completeHypergraph n k →
      E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset (Fin n))) 2 := by
  intro E hEF hEcard
  by_cases hne : E.Nonempty
  · by_contra hno
    obtain ⟨A, hAE, hsurj⟩ := exists_fin7_cover hne hEcard
    have hAcard : ∀ i : Fin 7, (A i).card = k := fun i ↦ hEF (hAE i)
    let M : Fin n → Finset (Fin 7) := fun v ↦ Finset.univ.filter (fun i : Fin 7 ↦ v ∉ A i)
    have hMint : ∀ u v : Fin n, (M u ∩ M v).Nonempty := by
      intro u v
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hno
      refine ⟨{u, v}, Finset.card_le_two, ?_⟩
      intro e heE
      obtain ⟨i, rfl⟩ := hsurj e heE
      by_cases hu : u ∈ A i
      · exact ⟨u, by simp, hu⟩
      · have hv : v ∈ A i := by
          by_contra hv'
          have himem : i ∈ M u ∩ M v :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv'⟩⟩
          rw [hemp] at himem
          exact Finset.notMem_empty i himem
        exact ⟨v, by simp, hv⟩
    have hcol : ∀ i : Fin 7,
        (Finset.univ.filter (fun v : Fin n ↦ i ∈ M v)).card = n - k := by
      intro i
      have heq : Finset.univ.filter (fun v : Fin n ↦ i ∈ M v) =
          (Finset.univ : Finset (Fin n)) \ A i := by
        ext v; simp [M]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard i]
    have hge3 : ∀ v : Fin n, 3 ≤ (M v).card := by
      intro v
      by_contra hlt3
      have h012 : (M v).card = 0 ∨ (M v).card = 1 ∨ (M v).card = 2 := by omega
      have hex2 : ∃ i₁ i₂ : Fin 7, M v ⊆ {i₁, i₂} := by
        rcases h012 with h0 | h1 | h2
        · rw [Finset.card_eq_zero] at h0; exact ⟨0, 0, by simp [h0]⟩
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; exact ⟨a, a, by simp [ha]⟩
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2; exact ⟨a, b, by simp [hab]⟩
      obtain ⟨i₁, i₂, hsub⟩ := hex2
      let Bad := (Finset.univ.filter (fun u ↦ i₁ ∈ M u)) ∪
        (Finset.univ.filter (fun u ↦ i₂ ∈ M u))
      have hBad : Bad.card < (Finset.univ : Finset (Fin n)).card := by
        have h1 : Bad.card ≤ (Finset.univ.filter (fun u ↦ i₁ ∈ M u)).card +
            (Finset.univ.filter (fun u ↦ i₂ ∈ M u)).card := Finset.card_union_le _ _
        rw [hcol i₁, hcol i₂] at h1
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hrem : ((Finset.univ : Finset (Fin n)) \ Bad).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        exact (not_le_of_gt hBad) (Finset.card_le_card he)
      obtain ⟨u, hu⟩ := hrem
      have huBad : u ∉ Bad := (Finset.mem_sdiff.mp hu).2
      obtain ⟨j, hj⟩ := hMint v u
      have hjv : j ∈ {i₁, i₂} := hsub (Finset.mem_inter.mp hj).1
      have hju : j ∈ M u := (Finset.mem_inter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjv
      rcases hjv with rfl | rfl
      · exact huBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩))
      · exact huBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩))
    have hsumM : (∑ v : Fin n, (M v).card) = 7 * (n - k) := by
      have hcard_eq : ∀ S : Finset (Fin 7), S.card = ∑ i : Fin 7, if i ∈ S then 1 else 0 := by
        intro S
        have hS : S = Finset.univ.filter (fun i : Fin 7 ↦ i ∈ S) := by ext i; simp
        conv_lhs => rw [hS]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [hcard_eq (M _)]
      rw [Finset.sum_comm]
      have hcol_sum : ∀ i : Fin 7,
          (∑ v : Fin n, if i ∈ M v then 1 else 0) = n - k := by
        intro i
        rw [← hcol i, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp only [hcol_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hadd : (∑ v : Fin n, ((M v).card - 3)) +
        (∑ _v : Fin n, 3) = ∑ v : Fin n, (M v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have := hge3 v; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsumM] at hadd
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, by simp, fun _ he ↦ False.elim (by simp at he)⟩

/-- Baseline complete-hypergraph lower bound `⌈3k/4⌉ ≤ f(k, 7)` for all `k ≥ 1`. -/
theorem ceil_three_quarters_le_f {k : ℕ} (hk : 1 ≤ k) : (3 * k + 3) / 4 ≤ f k 7 := by
  let n : ℕ := (7 * k - 1) / 4
  have hkn : k ≤ n := by dsimp only [n]; omega
  have h47 : 4 * n < 7 * k := by dsimp only [n]; omega
  have htau : (3 * k + 3) / 4 = n - k + 1 := by dsimp only [n]; omega
  rw [htau]
  refine le_f_of_witness (by omega) (Fin n) (completeHypergraph n k)
    (completeHypergraph_uniform n k) (complete_has_prop_seven_two_of_four_mul_lt hkn h47) ?_
  intro b' hb'
  exact not_hasFiniteTransversal_complete (by omega) (by omega)

end Erdos644

end
