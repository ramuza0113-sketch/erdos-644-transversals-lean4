module

public import Erdos644.Basic

open scoped Classical

/-!
# Explicit Four-Candidate Global Transversal Theorem (`Theorem 2`) and `f(k, 7) ≤ k`

We prove:
1. `four_candidate_global_transversal`: For any hypergraph `F` with property `(7, 2)` and any
   three edges `A₁, A₂, A₃ ∈ F` with `A₁ ∩ A₂ ∩ A₃ = ∅`, covering `A₂ \ A₁ ⊆ X₀ ∪ X₁`,
   `A₃ \ A₂ ⊆ Y₀ ∪ Y₁`, and `A₁ \ A₃ ⊆ Z₀ ∪ Z₁` guarantees that at least one of the four sets
   `X₀ ∪ Y₀ ∪ Z₀`, `X₀ ∪ Y₁ ∪ Z₁`, `X₁ ∪ Y₀ ∪ Z₁`, `X₁ ∪ Y₁ ∪ Z₀` is a global transversal of `F`.
2. `complementary_pair_four_cover_bound`: Choosing floor/ceiling halves yields a global
   transversal of size at most `fourCoverBudget |A₂ \ A₁| |A₃ \ A₂| |A₁ \ A₃|`, which for
   `k`-uniform triples equals `⌊(3k - |A₁ ∩ A₂| - |A₁ ∩ A₃| - |A₂ ∩ A₃| + 1)/2⌋` whenever the
   number of odd differences is not `2` (and `+ 2` otherwise).
3. `isValidBound_self_of_seven_le` and `f_le_self_of_seven_le`: For all `k ≥ 2` and `r ≥ 7`,
   `f(k, r) ≤ k`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos644

/-- Balanced four-cover budget `B(g₁, g₂, g₃)` achieved by floor/ceiling splitting. -/
def fourCoverBudget (g₁ g₂ g₃ : ℕ) : ℕ :=
  if g₁ % 2 + g₂ % 2 + g₃ % 2 = 2 then (g₁ + g₂ + g₃ + 2) / 2
  else (g₁ + g₂ + g₃ + 1) / 2

theorem fourCoverBudget_le_half_add_two (g₁ g₂ g₃ : ℕ) :
    fourCoverBudget g₁ g₂ g₃ ≤ (g₁ + g₂ + g₃ + 2) / 2 := by
  unfold fourCoverBudget
  split_ifs <;> omega

/-- Helper: split any `Finset` `A` into two subsets `A₀, A₁` of sizes `a` and `A.card - a`. -/
theorem exists_split_card {V : Type} (A : Finset V) {a : ℕ} (ha : a ≤ A.card) :
    ∃ A₀ A₁ : Finset V, A ⊆ A₀ ∪ A₁ ∧ A₀.card = a ∧ A₁.card = A.card - a := by
  classical
  obtain ⟨A₀, hA₀, hcard₀⟩ := Finset.exists_subset_card_eq ha
  have hdiff : (A \ A₀).card = A.card - a := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA₀, hcard₀]
  refine ⟨A₀, A \ A₀, ?_, hcard₀, hdiff⟩
  intro x hx
  by_cases hx0 : x ∈ A₀
  · exact Finset.mem_union_left _ hx0
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)

/-- Helper: if `S` is not a global transversal of `F` (`S.card ≤ b`), some edge of `F` misses `S`. -/
theorem exists_disjoint_of_not_transversal {V : Type} {F : Set (Finset V)} {b : ℕ}
    (hno : ¬ HasFiniteTransversal F b) {S : Finset V} (hS : S.card ≤ b) :
    ∃ e ∈ F, Disjoint S e := by
  classical
  by_contra hall
  push Not at hall
  apply hno
  refine ⟨S, hS, fun e he ↦ ?_⟩
  exact Finset.not_disjoint_iff.mp (hall e he)

/-- **Theorem 2a (Explicit Four-Candidate Global Transversal Theorem).**
If `F` satisfies property `(7, 2)` and `A₁, A₂, A₃ ∈ F` have empty triple intersection, then for
any binary covers of `A₂ \ A₁`, `A₃ \ A₂`, and `A₁ \ A₃`, at least one of the four complementary-pair
unions hits every edge in `F`. -/
theorem four_candidate_global_transversal {V : Type} {F : Set (Finset V)}
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    {A₁ A₂ A₃ : Finset V} (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃))
    {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : Finset V}
    (hX : A₂ \ A₁ ⊆ X₀ ∪ X₁) (hY : A₃ \ A₂ ⊆ Y₀ ∪ Y₁) (hZ : A₁ \ A₃ ⊆ Z₀ ∪ Z₁) :
    (∀ e ∈ F, ∃ v ∈ X₀ ∪ Y₀ ∪ Z₀, v ∈ e) ∨
    (∀ e ∈ F, ∃ v ∈ X₀ ∪ Y₁ ∪ Z₁, v ∈ e) ∨
    (∀ e ∈ F, ∃ v ∈ X₁ ∪ Y₀ ∪ Z₁, v ∈ e) ∨
    (∀ e ∈ F, ∃ v ∈ X₁ ∪ Y₁ ∪ Z₀, v ∈ e) := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨⟨A₄, h₄, hm₄⟩, ⟨A₅, h₅, hm₅⟩, ⟨A₆, h₆, hm₆⟩, ⟨A₇, h₇, hm₇⟩⟩
  let E : Finset (Finset V) := {A₁, A₂, A₃, A₄, A₅, A₆, A₇}
  have hEF : (↑E : Set (Finset V)) ⊆ F := by
    intro e he
    simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEcard : E.card ≤ 7 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  obtain ⟨S, hScard, hhit⟩ := hl E hEF hEcard
  obtain ⟨v₁, hv₁S, hv₁A₁⟩ := hhit A₁ (by simp [E])
  obtain ⟨v₂, hv₂S, hv₂A₂⟩ := hhit A₂ (by simp [E])
  obtain ⟨v₃, hv₃S, hv₃A₃⟩ := hhit A₃ (by simp [E])
  -- By `S.card ≤ 2`, two of `v₁, v₂, v₃` must coincide!
  have hpair : (∃ u w : V, u ∈ S ∧ w ∈ S ∧
      u ∈ A₂ \ A₁ ∧ (w ∈ A₃ \ A₂ ∨ w ∈ A₁ \ A₃)) ∨
      (∃ u w : V, u ∈ S ∧ w ∈ S ∧ u ∈ A₃ \ A₂ ∧ w ∈ A₁ \ A₃) := by
    -- Any `S` of size `≤ 2` hitting `A₁, A₂, A₃` with `A₁ ∩ A₂ ∩ A₃ = ∅` cannot be `{v}` (`v` would hit all 3).
    -- In fact: since `v₁ ∈ A₁`, `v₁ ∉ A₂ \ A₁`; wait — could `v₁ ∈ A₁ ∩ A₂`?
    -- Check all cases of membership of `v₁, v₂, v₃` in `A₁, A₂, A₃`!
    by_cases hv13 : v₁ ∈ A₃
    · -- `v₁ ∈ A₁ ∩ A₃`, so `v₁ ∉ A₂` by `htrip`. Also `v₂ ∈ A₂`, so `v₂ ∈ A₂ \ A₁` or `v₂ ∈ A₁ ∩ A₂` (hence `v₂ ∉ A₃`, `v₂ ∈ A₁ \ A₃`!).
      have hv1_not2 : v₁ ∉ A₂ := fun h ↦ htrip v₁ ⟨hv₁A₁, h, hv13⟩
      have hv1_Y : v₁ ∈ A₃ \ A₂ := Finset.mem_sdiff.mpr ⟨hv13, hv1_not2⟩
      by_cases hv21 : v₂ ∈ A₁
      · have hv2_not3 : v₂ ∉ A₃ := fun h ↦ htrip v₂ ⟨hv21, hv₂A₂, h⟩
        exact Or.inr ⟨v₁, v₂, hv₁S, hv₂S, hv1_Y, Finset.mem_sdiff.mpr ⟨hv21, hv2_not3⟩⟩
      · exact Or.inl ⟨v₂, v₁, hv₂S, hv₁S, Finset.mem_sdiff.mpr ⟨hv₂A₂, hv21⟩, Or.inl hv1_Y⟩
    · -- `v₁ ∈ A₁ \ A₃`!
      have hv1_Z : v₁ ∈ A₁ \ A₃ := Finset.mem_sdiff.mpr ⟨hv₁A₁, hv13⟩
      by_cases hv32 : v₃ ∈ A₂
      · have hv3_not1 : v₃ ∉ A₁ := fun h ↦ htrip v₃ ⟨h, hv32, hv₃A₃⟩
        exact Or.inl ⟨v₃, v₁, hv₃S, hv₁S, Finset.mem_sdiff.mpr ⟨hv32, hv3_not1⟩, Or.inr hv1_Z⟩
      · exact Or.inr ⟨v₃, v₁, hv₃S, hv₁S, Finset.mem_sdiff.mpr ⟨hv₃A₃, hv32⟩, hv1_Z⟩
  -- Wait: we ALSO need that EVERY vertex of `S` lies in `S_j` for some `j`, OR even simpler:
  -- `{u, w} = S`!! Wait: why does `{u, w} = S` hold above?!
  -- Because `u ≠ w` (since `A₂ \ A₁`, `A₃ \ A₂`, `A₁ \ A₃` are PAIRWISE DISJOINT!) AND `u ∈ S`, `w ∈ S`, `S.card ≤ 2`!
  -- If `S.card ≤ 2` and `u ∈ S`, `w ∈ S` with `u ≠ w`, then `S = {u, w}`!!
  have eq_pair_of_mem {u w : V} (huS : u ∈ S) (hwS : w ∈ S) (hne : u ≠ w) : S = {u, w} := by
    have hsub : ({u, w} : Finset V) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc : ({u, w} : Finset V).card = 2 := by simp [hne]
    exact Finset.eq_of_subset_of_card_le hsub (by omega) |>.symm
  have kill_edge {S_j A_j : Finset V} (hA_j : A_j ∈ E)
      (hm : ∀ x ∈ S_j, x ∉ A_j) {u w : V} (hS : S = {u, w}) (hu : u ∈ S_j) (hw : w ∈ S_j) :
      False := by
    obtain ⟨z, hzS, hzA⟩ := hhit A_j hA_j
    rw [hS] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl
    · exact hm z hu hzA
    · exact hm z hw hzA
  rcases hpair with ⟨u, w, huS, hwS, huX, hwY | hwZ⟩ | ⟨u, w, huS, hwS, huY, hwZ⟩
  · have hne : u ≠ w := fun h ↦ (Finset.mem_sdiff.mp hwY).2 (h ▸ (Finset.mem_sdiff.mp huX).1)
    have hS := eq_pair_of_mem huS hwS hne
    rcases Finset.mem_union.mp (hX huX) with hu0 | hu1 <;>
    rcases Finset.mem_union.mp (hY hwY) with hw0 | hw1
    · exact kill_edge (by simp [E]) hm₄ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu0))
        (Finset.mem_union_left _ (Finset.mem_union_right _ hw0))
    · exact kill_edge (by simp [E]) hm₅ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu0))
        (Finset.mem_union_left _ (Finset.mem_union_right _ hw1))
    · exact kill_edge (by simp [E]) hm₆ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu1))
        (Finset.mem_union_left _ (Finset.mem_union_right _ hw0))
    · exact kill_edge (by simp [E]) hm₇ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu1))
        (Finset.mem_union_left _ (Finset.mem_union_right _ hw1))
  · have hne : u ≠ w := fun h ↦ (Finset.mem_sdiff.mp huX).2 (h.symm ▸ (Finset.mem_sdiff.mp hwZ).1)
    have hS := eq_pair_of_mem huS hwS hne
    rcases Finset.mem_union.mp (hX huX) with hu0 | hu1 <;>
    rcases Finset.mem_union.mp (hZ hwZ) with hw0 | hw1
    · exact kill_edge (by simp [E]) hm₄ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu0))
        (Finset.mem_union_right _ hw0)
    · exact kill_edge (by simp [E]) hm₅ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu0))
        (Finset.mem_union_right _ hw1)
    · exact kill_edge (by simp [E]) hm₇ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu1))
        (Finset.mem_union_right _ hw0)
    · exact kill_edge (by simp [E]) hm₆ hS
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu1))
        (Finset.mem_union_right _ hw1)
  · have hne : u ≠ w := fun h ↦ (Finset.mem_sdiff.mp hwZ).2 (h ▸ (Finset.mem_sdiff.mp huY).1)
    have hS := eq_pair_of_mem huS hwS hne
    rcases Finset.mem_union.mp (hY huY) with hu0 | hu1 <;>
    rcases Finset.mem_union.mp (hZ hwZ) with hw0 | hw1
    · exact kill_edge (by simp [E]) hm₄ hS
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu0))
        (Finset.mem_union_right _ hw0)
    · exact kill_edge (by simp [E]) hm₆ hS
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu0))
        (Finset.mem_union_right _ hw1)
    · exact kill_edge (by simp [E]) hm₇ hS
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu1))
        (Finset.mem_union_right _ hw0)
    · exact kill_edge (by simp [E]) hm₅ hS
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu1))
        (Finset.mem_union_right _ hw1)

/-- **Theorem 2b (Complementary-Pair Four-Cover Cardinality Bound).**
Any hypergraph `F` with property `(7, 2)` containing three edges `A₁, A₂, A₃` with empty triple
intersection has a global transversal of size at most
`fourCoverBudget |A₂ \ A₁| |A₃ \ A₂| |A₁ \ A₃|`. -/
theorem complementary_pair_four_cover_bound {V : Type} {F : Set (Finset V)}
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    {A₁ A₂ A₃ : Finset V} (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃)) :
    HasFiniteTransversal F
      (fourCoverBudget (A₂ \ A₁).card (A₃ \ A₂).card (A₁ \ A₃).card) := by
  classical
  set g₁ := (A₂ \ A₁).card
  set g₂ := (A₃ \ A₂).card
  set g₃ := (A₁ \ A₃).card
  obtain ⟨X₀, X₁, hX, hx0, hx1⟩ := exists_split_card (A₂ \ A₁) (Nat.div_le_self g₁ 2)
  obtain ⟨Y₀, Y₁, hY, hy0, hy1⟩ := exists_split_card (A₃ \ A₂) (Nat.div_le_self g₂ 2)
  obtain ⟨Z₀, Z₁, hZ, hz0, hz1⟩ := exists_split_card (A₁ \ A₃) (Nat.div_le_self g₃ 2)
  have card3 {A B C : Finset V} : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hb4 : (X₀ ∪ Y₀ ∪ Z₀).card ≤ fourCoverBudget g₁ g₂ g₃ := by
    refine card3.trans ?_; unfold fourCoverBudget; split_ifs <;> omega
  have hb5 : (X₀ ∪ Y₁ ∪ Z₁).card ≤ fourCoverBudget g₁ g₂ g₃ := by
    refine card3.trans ?_; unfold fourCoverBudget; split_ifs <;> omega
  have hb6 : (X₁ ∪ Y₀ ∪ Z₁).card ≤ fourCoverBudget g₁ g₂ g₃ := by
    refine card3.trans ?_; unfold fourCoverBudget; split_ifs <;> omega
  have hb7 : (X₁ ∪ Y₁ ∪ Z₀).card ≤ fourCoverBudget g₁ g₂ g₃ := by
    refine card3.trans ?_; unfold fourCoverBudget; split_ifs <;> omega
  rcases four_candidate_global_transversal hl h₁ h₂ h₃ htrip hX hY hZ with h | h | h | h
  · exact ⟨X₀ ∪ Y₀ ∪ Z₀, hb4, h⟩
  · exact ⟨X₀ ∪ Y₁ ∪ Z₁, hb5, h⟩
  · exact ⟨X₁ ∪ Y₀ ∪ Z₁, hb6, h⟩
  · exact ⟨X₁ ∪ Y₁ ∪ Z₀, hb7, h⟩

/-- Uniform specialization of Theorem 2b in terms of pairwise intersection sizes. -/
theorem complementary_pair_four_cover_uniform {V : Type} {F : Set (Finset V)} {k : ℕ}
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    {A₁ A₂ A₃ : Finset V} (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (hc₁ : A₁.card = k) (hc₂ : A₂.card = k) (hc₃ : A₃.card = k)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃)) :
    HasFiniteTransversal F
      ((3 * k - (A₁ ∩ A₂).card - (A₁ ∩ A₃).card - (A₂ ∩ A₃).card + 2) / 2) := by
  classical
  have hg₁ : (A₂ \ A₁).card + (A₁ ∩ A₂).card = k := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hc₂]
  have hg₂ : (A₃ \ A₂).card + (A₂ ∩ A₃).card = k := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hc₃]
  have hg₃ : (A₁ \ A₃).card + (A₁ ∩ A₃).card = k := by
    rw [Finset.card_sdiff_add_card_inter, hc₁]
  obtain ⟨S, hS, hhit⟩ := complementary_pair_four_cover_bound hl h₁ h₂ h₃ htrip
  refine ⟨S, hS.trans ((fourCoverBudget_le_half_add_two _ _ _).trans ?_), hhit⟩
  omega

/-- Non-adaptive 5-cover proof that `IsValidBound k r 2 k` holds for all `k ≥ 2` and `r ≥ 7`. -/
theorem isValidBound_self_of_seven_le {k r : ℕ} (hk : 2 ≤ k) (hr : 7 ≤ r) :
    IsValidBound k r 2 k := by
  intro V F hu hl
  classical
  by_contra hno
  obtain ⟨A₁, h₁, _⟩ := exists_disjoint_of_not_transversal hno (S := ∅) (by simp)
  obtain ⟨A₂, h₂, hd₁₂⟩ :=
    exists_disjoint_of_not_transversal hno (S := A₁) (by rw [hu A₁ h₁])
  have hc₁ : A₁.card = k := hu A₁ h₁
  have hc₂ : A₂.card = k := hu A₂ h₂
  set a := k / 2
  set b := k - a
  obtain ⟨X₁, X₀, hX, hx1, hx0⟩ := exists_split_card A₁ (show a ≤ A₁.card by omega)
  obtain ⟨Y₀, Y₁, hY, hy0, hy1⟩ := exists_split_card A₂ (show a ≤ A₂.card by omega)
  obtain ⟨Y₁₀, Y₁₁, hY1, hy10, hy11⟩ := exists_split_card Y₁ (show a ≤ Y₁.card by omega)
  obtain ⟨A₃, h₃, hd₃⟩ := exists_disjoint_of_not_transversal hno (S := X₀ ∪ Y₀)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A₄, h₄, hd₄⟩ := exists_disjoint_of_not_transversal hno (S := X₁ ∪ Y₁)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A₅, h₅, hd₅⟩ := exists_disjoint_of_not_transversal hno (S := X₁ ∪ Y₀)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A₆, h₆, hd₆⟩ := exists_disjoint_of_not_transversal hno (S := X₀ ∪ Y₁₀)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A₇, h₇, hd₇⟩ := exists_disjoint_of_not_transversal hno (S := X₀ ∪ Y₁₁)
    ((Finset.card_union_le _ _).trans (by omega))
  let E : Finset (Finset V) := {A₁, A₂, A₃, A₄, A₅, A₆, A₇}
  have hEF : (↑E : Set (Finset V)) ⊆ F := by
    intro e he
    simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEcard : E.card ≤ r := by
    have h7 : E.card ≤ 7 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    exact h7.trans hr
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
  have kill {S_j A_j : Finset V} (hAj : A_j ∈ E) (hdj : Disjoint S_j A_j)
      (hu : u ∈ S_j) (hw : w ∈ S_j) : False := by
    obtain ⟨z, hzS, hzA⟩ := hhit A_j hAj
    rw [hS] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl
    · exact Finset.disjoint_left.mp hdj hu hzA
    · exact Finset.disjoint_left.mp hdj hw hzA
  rcases Finset.mem_union.mp (hX huA₁) with hu1 | hu0 <;>
  rcases Finset.mem_union.mp (hY hwA₂) with hw0 | hw1
  · exact kill (by simp [E]) hd₅ (Finset.mem_union_left _ hu1) (Finset.mem_union_right _ hw0)
  · exact kill (by simp [E]) hd₄ (Finset.mem_union_left _ hu1) (Finset.mem_union_right _ hw1)
  · exact kill (by simp [E]) hd₃ (Finset.mem_union_left _ hu0) (Finset.mem_union_right _ hw0)
  · rcases Finset.mem_union.mp (hY1 hw1) with hw10 | hw11
    · exact kill (by simp [E]) hd₆ (Finset.mem_union_left _ hu0) (Finset.mem_union_right _ hw10)
    · exact kill (by simp [E]) hd₇ (Finset.mem_union_left _ hu0) (Finset.mem_union_right _ hw11)

theorem f_le_self_of_seven_le {k r : ℕ} (hk : 2 ≤ k) (hr : 7 ≤ r) : f k r ≤ k :=
  f_le_of_isValidBound (isValidBound_self_of_seven_le hk hr)

end Erdos644

end
