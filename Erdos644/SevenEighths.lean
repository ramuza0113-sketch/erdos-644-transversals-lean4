module

public import Erdos644.Basic
public import Erdos644.FourCover
public import Erdos644.CompleteFamily

/-!
# Repaired `⌈7k/8⌉` Upper Bound (`Theorem 3`), `f(9, 7) = 8`, Super-Multiplicativity Counterexamples, and Affine Parity-Code Barrier (`Theorem 5`)

We formalize from first principles:
1. `isValidBound_ceil_seven_eighth` and `f_le_ceil_seven_eighth`: For all `k ≥ 8`,
   `f(k, 7) ≤ ⌈7k/8⌉ = (7 * k + 7) / 8`, repairing three boundary omissions in `[FKW99]` Theorem 2
   (odd-`s` Case 2 threshold `4q + ⌈s/2⌉`, Case 4 small-`a₁₂` dispatch, and Case 4 saturating
   `|B₂| = max(0, 7q - a₁₂)` at `(q, s, x, a₁₂) = (1, 6, 0, 8)`).
2. `f_nine_seven_eq_eight`: The new exact value `f(9, 7) = 8`.
3. `super_mult_counterexample_five` and `super_mult_counterexample_nine`: Formal refutation of
   exact super-multiplicativity `f(m k₀, 7) ≥ m f(k₀, 7)` at `k₀ = 5` and `k₀ = 9`.
4. `affine_parity_hypergraph_transversal_le` (`Theorem 5`): Every affine parity subhypergraph
   `{A : H · 1_A = b}` over `ℤ/2ℤ` with `cᵀ b = 1` admits the odd-parity support `X_c` as a global
   transversal.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace Erdos644

/-! ## Finite Maximum and `Finset` Superset/Partition Helpers -/

private theorem exists_max_le (P : ℕ → Prop) :
    ∀ (M : ℕ), (∃ y₀ ≤ M, P y₀) → ∃ x ≤ M, P x ∧ ∀ y ≤ M, P y → y ≤ x
  | 0, ⟨y₀, hy₀, hPy₀⟩ => by
    have h0 : y₀ = 0 := by omega
    subst h0
    exact ⟨0, le_rfl, hPy₀, fun y hy _ ↦ hy⟩
  | M + 1, ⟨y₀, hy₀, hPy₀⟩ => by
    by_cases hM1 : P (M + 1)
    · exact ⟨M + 1, le_rfl, hM1, fun y hy _ ↦ hy⟩
    · have hy₀M : y₀ ≤ M := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hy₀) with hlt | rfl
        · exact Nat.le_of_lt_succ hlt
        · exact absurd hPy₀ hM1
      obtain ⟨x, hxM, hPx, hmax⟩ := exists_max_le P M ⟨y₀, hy₀M, hPy₀⟩
      refine ⟨x, by omega, hPx, fun y hy hPy ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hy) with hlt | rfl
      · exact hmax y (Nat.le_of_lt_succ hlt) hPy
      · exact absurd hPy hM1

/-- Extend `A₀ ⊆ A` to `B` with `A₀ ⊆ B ⊆ A` and `B.card = m`. -/
private theorem exists_superset_card_eq {V : Type} {A₀ A : Finset V} {m : ℕ}
    (hsub : A₀ ⊆ A) (hlo : A₀.card ≤ m) (hhi : m ≤ A.card) :
    ∃ B : Finset V, A₀ ⊆ B ∧ B ⊆ A ∧ B.card = m := by
  have hrem : m - A₀.card ≤ (A \ A₀).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint A₀ D := Finset.disjoint_left.mpr fun x hx0 hxD ↦
    (Finset.mem_sdiff.mp (hDsub hxD)).2 hx0
  refine ⟨A₀ ∪ D, Finset.subset_union_left,
    Finset.union_subset hsub (hDsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hDcard]
  omega

/-- Venn-cell sizes of a good triple `(A₁, A₂, A₃)` (`A₁ ∩ A₂ ∩ A₃ = ∅`) of `r`-sets. -/
private theorem good_triple_sdiff_cards {V : Type} {A₁ A₂ A₃ : Finset V} {r : ℕ}
    (hc₁ : A₁.card = r) (hc₂ : A₂.card = r) (hc₃ : A₃.card = r)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃)) :
    (A₁ ∩ A₂).card + (A₁ ∩ A₃).card ≤ r ∧
    (A₁ ∩ A₂).card + (A₂ ∩ A₃).card ≤ r ∧
    (A₁ ∩ A₃).card + (A₂ ∩ A₃).card ≤ r ∧
    (A₁ \ (A₂ ∪ A₃)).card = r - (A₁ ∩ A₂).card - (A₁ ∩ A₃).card ∧
    (A₂ \ (A₁ ∪ A₃)).card = r - (A₁ ∩ A₂).card - (A₂ ∩ A₃).card ∧
    (A₃ \ (A₁ ∪ A₂)).card = r - (A₁ ∩ A₃).card - (A₂ ∩ A₃).card := by
  have hd1 : Disjoint (A₁ ∩ A₂) (A₁ ∩ A₃) := Finset.disjoint_left.mpr fun v h12 h13 ↦
    htrip v ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp h12).2,
      (Finset.mem_inter.mp h13).2⟩
  have hd2 : Disjoint (A₁ ∩ A₂) (A₂ ∩ A₃) := Finset.disjoint_left.mpr fun v h12 h23 ↦
    htrip v ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp h12).2,
      (Finset.mem_inter.mp h23).2⟩
  have hd3 : Disjoint (A₁ ∩ A₃) (A₂ ∩ A₃) := Finset.disjoint_left.mpr fun v h13 h23 ↦
    htrip v ⟨(Finset.mem_inter.mp h13).1, (Finset.mem_inter.mp h23).1,
      (Finset.mem_inter.mp h13).2⟩
  have hi1 : (A₂ ∪ A₃) ∩ A₁ = (A₁ ∩ A₂) ∪ (A₁ ∩ A₃) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have hi2 : (A₁ ∪ A₃) ∩ A₂ = (A₁ ∩ A₂) ∪ (A₂ ∩ A₃) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have hi3 : (A₁ ∪ A₂) ∩ A₃ = (A₁ ∩ A₃) ∪ (A₂ ∩ A₃) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have hle1 : (A₁ ∩ A₂).card + (A₁ ∩ A₃).card ≤ r := by
    rw [← Finset.card_union_of_disjoint hd1, ← hi1, ← hc₁]
    exact Finset.card_le_card Finset.inter_subset_right
  have hle2 : (A₁ ∩ A₂).card + (A₂ ∩ A₃).card ≤ r := by
    rw [← Finset.card_union_of_disjoint hd2, ← hi2, ← hc₂]
    exact Finset.card_le_card Finset.inter_subset_right
  have hle3 : (A₁ ∩ A₃).card + (A₂ ∩ A₃).card ≤ r := by
    rw [← Finset.card_union_of_disjoint hd3, ← hi3, ← hc₃]
    exact Finset.card_le_card Finset.inter_subset_right
  refine ⟨hle1, hle2, hle3, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff, hi1, Finset.card_union_of_disjoint hd1, hc₁]; omega
  · rw [Finset.card_sdiff, hi2, Finset.card_union_of_disjoint hd2, hc₂]; omega
  · rw [Finset.card_sdiff, hi3, Finset.card_union_of_disjoint hd3, hc₃]; omega

/-- Canonical 3-branch decomposition of any `2`-transversal of a good triple `(A₁, A₂, A₃)` among
7 edges `A₁, …, A₇`. -/
private theorem good_triple_seven_hit_decomp {V : Type} {F : Set (Finset V)}
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : Finset V}
    (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (h₄ : A₄ ∈ F) (h₅ : A₅ ∈ F) (h₆ : A₆ ∈ F) (h₇ : A₇ ∈ F)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃)) :
    ∃ x y : V,
      (x ∈ A₄ ∨ y ∈ A₄) ∧ (x ∈ A₅ ∨ y ∈ A₅) ∧ (x ∈ A₆ ∨ y ∈ A₆) ∧ (x ∈ A₇ ∨ y ∈ A₇) ∧
      ((x ∈ A₁ ∩ A₂ ∧ y ∈ A₃) ∨
       (x ∈ A₁ ∩ A₃ ∧ y ∈ A₂ \ A₁) ∨
       (x ∈ A₂ ∩ A₃ ∧ y ∈ A₁ \ (A₂ ∪ A₃))) := by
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
  have hcol : v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
    by_contra hdist
    push Not at hdist
    rcases hdist with ⟨h12, h13, h23⟩
    have hsub : ({v₁, v₂, v₃} : Finset V) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    simp [h12, h13, h23] at hc
    omega
  have mk_hits {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hne : x ≠ y) :
      (x ∈ A₄ ∨ y ∈ A₄) ∧ (x ∈ A₅ ∨ y ∈ A₅) ∧ (x ∈ A₆ ∨ y ∈ A₆) ∧ (x ∈ A₇ ∨ y ∈ A₇) := by
    have hS : S = {x, y} := by
      have hsub : ({x, y} : Finset V) ⊆ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hc : ({x, y} : Finset V).card = 2 := by simp [hne]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have one_hit (Aj : Finset V) (hAj : Aj ∈ E) : x ∈ Aj ∨ y ∈ Aj := by
      obtain ⟨z, hzS, hzA⟩ := hhit Aj hAj
      rw [hS] at hzS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exact Or.inl hzA
      · exact Or.inr hzA
    exact ⟨one_hit A₄ (by simp [E]), one_hit A₅ (by simp [E]),
      one_hit A₆ (by simp [E]), one_hit A₇ (by simp [E])⟩
  rcases hcol with rfl | rfl | rfl
  · -- `v₁ ∈ A₁ ∩ A₂`, `v₃ ∈ A₃`, and `v₁ ≠ v₃` by `htrip`.
    have hne : v₁ ≠ v₃ := fun h ↦ htrip v₁ ⟨hv₁A₁, hv₂A₂, h ▸ hv₃A₃⟩
    exact ⟨v₁, v₃, (mk_hits hv₁S hv₃S hne).1, (mk_hits hv₁S hv₃S hne).2.1,
      (mk_hits hv₁S hv₃S hne).2.2.1, (mk_hits hv₁S hv₃S hne).2.2.2,
      Or.inl ⟨Finset.mem_inter.mpr ⟨hv₁A₁, hv₂A₂⟩, hv₃A₃⟩⟩
  · -- `v₁ ∈ A₁ ∩ A₃`, `v₂ ∈ A₂`, `v₁ ≠ v₂`.
    have hne : v₁ ≠ v₂ := fun h ↦ htrip v₁ ⟨hv₁A₁, h ▸ hv₂A₂, hv₃A₃⟩
    by_cases hv21 : v₂ ∈ A₁
    · exact ⟨v₂, v₁, (mk_hits hv₂S hv₁S hne.symm).1, (mk_hits hv₂S hv₁S hne.symm).2.1,
        (mk_hits hv₂S hv₁S hne.symm).2.2.1, (mk_hits hv₂S hv₁S hne.symm).2.2.2,
        Or.inl ⟨Finset.mem_inter.mpr ⟨hv21, hv₂A₂⟩, hv₃A₃⟩⟩
    · exact ⟨v₁, v₂, (mk_hits hv₁S hv₂S hne).1, (mk_hits hv₁S hv₂S hne).2.1,
        (mk_hits hv₁S hv₂S hne).2.2.1, (mk_hits hv₁S hv₂S hne).2.2.2,
        Or.inr (Or.inl ⟨Finset.mem_inter.mpr ⟨hv₁A₁, hv₃A₃⟩,
          Finset.mem_sdiff.mpr ⟨hv₂A₂, hv21⟩⟩)⟩
  · -- `v₂ ∈ A₂ ∩ A₃`, `v₁ ∈ A₁`, `v₂ ≠ v₁`.
    have hne : v₂ ≠ v₁ := fun h ↦ htrip v₂ ⟨h ▸ hv₁A₁, hv₂A₂, hv₃A₃⟩
    by_cases hv12 : v₁ ∈ A₂
    · exact ⟨v₁, v₂, (mk_hits hv₁S hv₂S hne.symm).1, (mk_hits hv₁S hv₂S hne.symm).2.1,
        (mk_hits hv₁S hv₂S hne.symm).2.2.1, (mk_hits hv₁S hv₂S hne.symm).2.2.2,
        Or.inl ⟨Finset.mem_inter.mpr ⟨hv₁A₁, hv12⟩, hv₃A₃⟩⟩
    · by_cases hv13 : v₁ ∈ A₃
      · have hv2_not1 : v₂ ∉ A₁ := fun h ↦ htrip v₂ ⟨h, hv₂A₂, hv₃A₃⟩
        exact ⟨v₁, v₂, (mk_hits hv₁S hv₂S hne.symm).1, (mk_hits hv₁S hv₂S hne.symm).2.1,
          (mk_hits hv₁S hv₂S hne.symm).2.2.1, (mk_hits hv₁S hv₂S hne.symm).2.2.2,
          Or.inr (Or.inl ⟨Finset.mem_inter.mpr ⟨hv₁A₁, hv13⟩,
            Finset.mem_sdiff.mpr ⟨hv₂A₂, hv2_not1⟩⟩)⟩
      · have hv1_not23 : v₁ ∉ A₂ ∪ A₃ := by simp [hv12, hv13]
        exact ⟨v₂, v₁, (mk_hits hv₂S hv₁S hne).1, (mk_hits hv₂S hv₁S hne).2.1,
          (mk_hits hv₂S hv₁S hne).2.2.1, (mk_hits hv₂S hv₁S hne).2.2.2,
          Or.inr (Or.inr ⟨Finset.mem_inter.mpr ⟨hv₂A₂, hv₃A₃⟩,
            Finset.mem_sdiff.mpr ⟨hv₁A₁, hv1_not23⟩⟩)⟩

/-! ## Sorted Lemma 1 of `[FKW99]` (Pages 281–283) -/

private theorem fkw_lemma1_sorted {V : Type} {F : Set (Finset V)} {q s : ℕ}
    (hq : 1 ≤ q) (hs : s ≤ 7)
    (hu : ∀ e ∈ F, e.card = 8 * q + s)
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    (hno : ¬ HasFiniteTransversal F (7 * q + s))
    {A₁ A₂ A₃ : Finset V} (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃))
    (hord1 : (A₁ ∩ A₃).card ≤ (A₁ ∩ A₂).card)
    (hord2 : (A₂ ∩ A₃).card ≤ (A₁ ∩ A₃).card)
    (hc2 : (A₁ ∩ A₂).card ≤ 4 * q + (s + 1) / 2)
    (hc3 : 2 * (A₁ ∩ A₃).card ≤ 6 * q + s)
    (hc4 : (A₁ ∩ A₃).card + (A₂ ∩ A₃).card ≤ 5 * q + s) : False := by
  set r := 8 * q + s
  set T := 7 * q + s
  obtain ⟨hle1, hle2, hle3, hP1, hP2, hP3⟩ :=
    good_triple_sdiff_cards (hu A₁ h₁) (hu A₂ h₂) (hu A₃ h₃) htrip
  set A₁₂ := A₁ ∩ A₂
  set A₁₃ := A₁ ∩ A₃
  set A₂₃ := A₂ ∩ A₃
  set a₁₂ := A₁₂.card
  have ha12_def : a₁₂ = (A₁ ∩ A₂).card := rfl
  set a₁₃ := A₁₃.card
  set a₂₃ := A₂₃.card
  have hd13_23 : Disjoint A₁₃ A₂₃ := Finset.disjoint_left.mpr fun v h13 h23 ↦
    htrip v ⟨(Finset.mem_inter.mp h13).1, (Finset.mem_inter.mp h23).1,
      (Finset.mem_inter.mp h13).2⟩
  by_cases hcase : 2 * a₁₃ ≤ q + a₁₂
  · -- Case 1 of Lemma 1 (`2 * a₁₃ ≤ q + a₁₂`)
    obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq
      (s := A₃ \ (A₁ ∪ A₂)) (n := T - a₁₂) (by omega)
    have hA13_sub : A₁₃ ⊆ A₃ \ B₀ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hv).2, fun hB ↦ (Finset.mem_sdiff.mp (hB₀sub hB)).2
        (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)⟩
    have hA23_sub : A₂₃ ⊆ (A₃ \ B₀) \ A₁₃ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
        fun hB ↦ (Finset.mem_sdiff.mp (hB₀sub hB)).2
          (Finset.mem_union_right _ (Finset.mem_inter.mp hv).1)⟩,
        Finset.disjoint_right.mp hd13_23 hv⟩
    have hcA3B0 : (A₃ \ B₀).card = q + a₁₂ := by
      have hsub3 : B₀ ⊆ A₃ := hB₀sub.trans Finset.sdiff_subset
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub3, hu A₃ h₃, hB₀card]
      omega
    -- Extend `A₁₃ ⊆ B₁ ⊆ (A₃ \ B₀) \ A₂₃` of size `(q + a₁₂) / 2`, and set `B₂ := (A₃ \ B₀) \ B₁`!
    have hA13_sub' : A₁₃ ⊆ (A₃ \ B₀) \ A₂₃ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨hA13_sub hv, Finset.disjoint_left.mp hd13_23 hv⟩
    have hc_rem3 : ((A₃ \ B₀) \ A₂₃).card = (q + a₁₂) - a₂₃ := by
      have h23_sub3 : A₂₃ ⊆ A₃ \ B₀ := fun v hv ↦ (Finset.mem_sdiff.mp (hA23_sub hv)).1
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h23_sub3, hcA3B0]
    obtain ⟨B₁, hA13_B1, hB1_sub', hB1card⟩ := exists_superset_card_eq hA13_sub'
      (m := (q + a₁₂) / 2) (by omega) (by omega)
    let B₂ : Finset V := (A₃ \ B₀) \ B₁
    have hB1_sub : B₁ ⊆ A₃ \ B₀ := hB1_sub'.trans Finset.sdiff_subset
    have hA23_B2 : A₂₃ ⊆ B₂ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (hA23_sub hv)).1,
        fun hB1 ↦ (Finset.mem_sdiff.mp (hB1_sub' hB1)).2 hv⟩
    have hB2card : B₂.card = (q + a₁₂ + 1) / 2 := by
      dsimp only [B₂]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_sub, hcA3B0, hB1card]
      omega
    obtain ⟨Bp1, hBp1sub, hBp1card⟩ := Finset.exists_subset_card_eq
      (s := A₁ \ (A₂ ∪ A₃)) (n := T - a₁₂ - B₂.card) (by omega)
    obtain ⟨Bp2, hBp2sub, hBp2card⟩ := Finset.exists_subset_card_eq
      (s := A₂ \ (A₁ ∪ A₃)) (n := T - a₁₂ - B₁.card) (by omega)
    let B₄ : Finset V := ((A₁ \ A₁₂) \ Bp1) ∪ ((A₂ \ A₁₂) \ Bp2)
    have hB4card : B₄.card ≤ T := by
      have hsub1 : Bp1 ⊆ A₁ \ A₁₂ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (hBp1sub hv)).1, fun h12 ↦
          (Finset.mem_sdiff.mp (hBp1sub hv)).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h12).2)⟩
      have hsub2 : Bp2 ⊆ A₂ \ A₁₂ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (hBp2sub hv)).1, fun h12 ↦
          (Finset.mem_sdiff.mp (hBp2sub hv)).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h12).1)⟩
      have hc1 : ((A₁ \ A₁₂) \ Bp1).card = r - a₁₂ - Bp1.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1, Finset.card_sdiff,
          Finset.inter_eq_left.mpr Finset.inter_subset_left, hu A₁ h₁]
      have hc2' : ((A₂ \ A₁₂) \ Bp2).card = r - a₁₂ - Bp2.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, Finset.card_sdiff,
          Finset.inter_eq_left.mpr Finset.inter_subset_right, hu A₂ h₂]
      refine (Finset.card_union_le _ _).trans ?_
      rw [hc1, hc2']
      omega
    obtain ⟨A₄, h₄, hd₄⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₀)
      ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨A₅, h₅, hd₅⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₁ ∪ Bp2)
      (((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
        (by omega))
    obtain ⟨A₆, h₆, hd₆⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₂ ∪ Bp1)
      (((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
        (by omega))
    obtain ⟨A₇, h₇, hd₇⟩ := exists_disjoint_of_not_transversal hno (S := B₄) hB4card
    obtain ⟨x, y, hhit4, hhit5, hhit6, hhit7, hbr⟩ :=
      good_triple_seven_hit_decomp hl h₁ h₂ h₃ h₄ h₅ h₆ h₇ htrip
    rcases hbr with ⟨hx12, hy3⟩ | ⟨hx13, hy21⟩ | ⟨hx23, hy123⟩
    · by_cases hyB0 : y ∈ B₀
      · rcases hhit4 with hx | hy
        · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_left _ hx12) hx
        · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_right _ hyB0) hy
      · have hy30 : y ∈ A₃ \ B₀ := Finset.mem_sdiff.mpr ⟨hy3, hyB0⟩
        by_cases hyB1 : y ∈ B₁
        · rcases hhit5 with hx | hy
          · exact Finset.disjoint_left.mp hd₅
              (Finset.mem_union_left _ (Finset.mem_union_left _ hx12)) hx
          · exact Finset.disjoint_left.mp hd₅
              (Finset.mem_union_left _ (Finset.mem_union_right _ hyB1)) hy
        · have hyB2 : y ∈ B₂ := Finset.mem_sdiff.mpr ⟨hy30, hyB1⟩
          rcases hhit6 with hx | hy
          · exact Finset.disjoint_left.mp hd₆
              (Finset.mem_union_left _ (Finset.mem_union_left _ hx12)) hx
          · exact Finset.disjoint_left.mp hd₆
              (Finset.mem_union_left _ (Finset.mem_union_right _ hyB2)) hy
    · have hxB4 : x ∈ B₄ := by
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp hx13).1, fun h12 ↦ htrip x
            ⟨(Finset.mem_inter.mp hx13).1, (Finset.mem_inter.mp h12).2,
              (Finset.mem_inter.mp hx13).2⟩⟩, fun hbp ↦ ?_⟩)
        exact (Finset.mem_sdiff.mp (hBp1sub hbp)).2
          (Finset.mem_union_right _ (Finset.mem_inter.mp hx13).2)
      have hyBp2 : y ∈ Bp2 := by
        rcases hhit7 with hx7 | hy7
        · exact absurd hx7 (Finset.disjoint_left.mp hd₇ hxB4)
        · by_contra hnot
          have hyB4 : y ∈ B₄ := Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy21).1,
              fun h12 ↦ (Finset.mem_sdiff.mp hy21).2 (Finset.mem_inter.mp h12).1⟩, hnot⟩)
          exact Finset.disjoint_left.mp hd₇ hyB4 hy7
      rcases hhit5 with hx5 | hy5
      · exact Finset.disjoint_left.mp hd₅
          (Finset.mem_union_left _ (Finset.mem_union_right _ (hA13_B1 hx13))) hx5
      · exact Finset.disjoint_left.mp hd₅ (Finset.mem_union_right _ hyBp2) hy5
    · have hxB4 : x ∈ B₄ := by
        refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp hx23).1, fun h12 ↦ htrip x
            ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp hx23).1,
              (Finset.mem_inter.mp hx23).2⟩⟩, fun hbp ↦ ?_⟩)
        exact (Finset.mem_sdiff.mp (hBp2sub hbp)).2
          (Finset.mem_union_right _ (Finset.mem_inter.mp hx23).2)
      have hyBp1 : y ∈ Bp1 := by
        rcases hhit7 with hx7 | hy7
        · exact absurd hx7 (Finset.disjoint_left.mp hd₇ hxB4)
        · by_contra hnot
          have hyB4 : y ∈ B₄ := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy123).1, fun h12 ↦
              (Finset.mem_sdiff.mp hy123).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h12).2)⟩,
              hnot⟩)
          exact Finset.disjoint_left.mp hd₇ hyB4 hy7
      rcases hhit6 with hx6 | hy6
      · exact Finset.disjoint_left.mp hd₆
          (Finset.mem_union_left _ (Finset.mem_union_right _ (hA23_B2 hx23))) hx6
      · exact Finset.disjoint_left.mp hd₆ (Finset.mem_union_right _ hyBp1) hy6
  · -- Case 2 of Lemma 1 (`2 * a₁₃ > q + a₁₂`)
    obtain ⟨B₁, hB1sub, hB1card⟩ := Finset.exists_subset_card_eq
      (s := A₂ \ (A₁ ∪ A₃)) (n := T - a₁₂ - a₁₃) (by omega)
    obtain ⟨B₂, hB2sub, hB2card⟩ := Finset.exists_subset_card_eq
      (s := A₃ \ (A₁ ∪ A₂)) (n := min (T - a₁₂) (r - a₁₃ - a₂₃)) (by omega)
    let B₃ : Finset V := (A₃ \ A₁) \ B₂
    have hB2_sub31 : B₂ ⊆ A₃ \ A₁ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (hB2sub hv)).1, fun h1 ↦
        (Finset.mem_sdiff.mp (hB2sub hv)).2 (Finset.mem_union_left _ h1)⟩
    have hB3card : B₃.card = r - a₁₃ - B₂.card := by
      dsimp only [B₃]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB2_sub31, Finset.card_sdiff, hu A₃ h₃]
    have hA23_B3 : A₂₃ ⊆ B₃ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
        fun h1 ↦ htrip v ⟨h1, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩⟩,
        fun hb2 ↦ (Finset.mem_sdiff.mp (hB2sub hb2)).2
          (Finset.mem_union_right _ (Finset.mem_inter.mp hv).1)⟩
    obtain ⟨B₄, hB4sub, hB4card⟩ := Finset.exists_subset_card_eq
      (s := A₁ \ (A₂ ∪ A₃)) (n := min (T - a₁₂ - B₃.card) (r - a₁₂ - a₁₃)) (by omega)
    let B₅ : Finset V := ((A₁ \ A₁₂) \ B₄) ∪ ((A₂ \ A₁₂) \ B₁)
    have hB5card : B₅.card ≤ T := by
      have hs4 : B₄ ⊆ A₁ \ A₁₂ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (hB4sub hv)).1, fun h12 ↦
          (Finset.mem_sdiff.mp (hB4sub hv)).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h12).2)⟩
      have hs1 : B₁ ⊆ A₂ \ A₁₂ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (hB1sub hv)).1, fun h12 ↦
          (Finset.mem_sdiff.mp (hB1sub hv)).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h12).1)⟩
      have hc4' : ((A₁ \ A₁₂) \ B₄).card = r - a₁₂ - B₄.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs4, Finset.card_sdiff,
          Finset.inter_eq_left.mpr Finset.inter_subset_left, hu A₁ h₁]
      have hc1' : ((A₂ \ A₁₂) \ B₁).card = r - a₁₂ - B₁.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs1, Finset.card_sdiff,
          Finset.inter_eq_left.mpr Finset.inter_subset_right, hu A₂ h₂]
      refine (Finset.card_union_le _ _).trans ?_
      rw [hc4', hc1']
      omega
    obtain ⟨A₄, h₄, hd₄⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ A₁₃ ∪ B₁)
      (((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
        (by omega))
    obtain ⟨A₅, h₅, hd₅⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₂)
      ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨A₆, h₆, hd₆⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₃ ∪ B₄)
      (((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
        (by omega))
    obtain ⟨A₇, h₇, hd₇⟩ := exists_disjoint_of_not_transversal hno (S := B₅) hB5card
    obtain ⟨x, y, hhit4, hhit5, hhit6, hhit7, hbr⟩ :=
      good_triple_seven_hit_decomp hl h₁ h₂ h₃ h₄ h₅ h₆ h₇ htrip
    rcases hbr with ⟨hx12, hy3⟩ | ⟨hx13, hy21⟩ | ⟨hx23, hy123⟩
    · by_cases hy1 : y ∈ A₁
      · have hy13 : y ∈ A₁₃ := Finset.mem_inter.mpr ⟨hy1, hy3⟩
        rcases hhit4 with hx4 | hy4
        · exact Finset.disjoint_left.mp hd₄
            (Finset.mem_union_left _ (Finset.mem_union_left _ hx12)) hx4
        · exact Finset.disjoint_left.mp hd₄
            (Finset.mem_union_left _ (Finset.mem_union_right _ hy13)) hy4
      · by_cases hyB2 : y ∈ B₂
        · rcases hhit5 with hx5 | hy5
          · exact Finset.disjoint_left.mp hd₅ (Finset.mem_union_left _ hx12) hx5
          · exact Finset.disjoint_left.mp hd₅ (Finset.mem_union_right _ hyB2) hy5
        · have hyB3 : y ∈ B₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hy3, hy1⟩, hyB2⟩
          rcases hhit6 with hx6 | hy6
          · exact Finset.disjoint_left.mp hd₆
              (Finset.mem_union_left _ (Finset.mem_union_left _ hx12)) hx6
          · exact Finset.disjoint_left.mp hd₆
              (Finset.mem_union_left _ (Finset.mem_union_right _ hyB3)) hy6
    · have hxB5 : x ∈ B₅ := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx13).1, fun h12 ↦
          htrip x ⟨(Finset.mem_inter.mp hx13).1, (Finset.mem_inter.mp h12).2,
            (Finset.mem_inter.mp hx13).2⟩⟩,
          fun hb4 ↦ (Finset.mem_sdiff.mp (hB4sub hb4)).2
            (Finset.mem_union_right _ (Finset.mem_inter.mp hx13).2)⟩)
      by_cases hyB1 : y ∈ B₁
      · rcases hhit4 with hx4 | hy4
        · exact Finset.disjoint_left.mp hd₄
            (Finset.mem_union_left _ (Finset.mem_union_right _ hx13)) hx4
        · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_right _ hyB1) hy4
      · have hyB5 : y ∈ B₅ := Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy21).1,
            fun h12 ↦ (Finset.mem_sdiff.mp hy21).2 (Finset.mem_inter.mp h12).1⟩, hyB1⟩)
        rcases hhit7 with hx7 | hy7
        · exact Finset.disjoint_left.mp hd₇ hxB5 hx7
        · exact Finset.disjoint_left.mp hd₇ hyB5 hy7
    · have hxB5 : x ∈ B₅ := Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx23).1, fun h12 ↦
          htrip x ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp hx23).1,
            (Finset.mem_inter.mp hx23).2⟩⟩,
          fun hb1 ↦ (Finset.mem_sdiff.mp (hB1sub hb1)).2
            (Finset.mem_union_right _ (Finset.mem_inter.mp hx23).2)⟩)
      by_cases hyB4 : y ∈ B₄
      · rcases hhit6 with hx6 | hy6
        · exact Finset.disjoint_left.mp hd₆
            (Finset.mem_union_left _ (Finset.mem_union_right _ (hA23_B3 hx23))) hx6
        · exact Finset.disjoint_left.mp hd₆ (Finset.mem_union_right _ hyB4) hy6
      · have hyB5 : y ∈ B₅ := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy123).1, fun h12 ↦
            (Finset.mem_sdiff.mp hy123).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h12).2)⟩,
            hyB4⟩)
        rcases hhit7 with hx7 | hy7
        · exact Finset.disjoint_left.mp hd₇ hxB5 hx7
        · exact Finset.disjoint_left.mp hd₇ hyB5 hy7

/-- Permutation-symmetric wrapper for Lemma 1 of `[FKW99]`. -/
private theorem fkw_lemma1 {V : Type} {F : Set (Finset V)} {q s : ℕ}
    (hq : 1 ≤ q) (hs : s ≤ 7)
    (hu : ∀ e ∈ F, e.card = 8 * q + s)
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    (hno : ¬ HasFiniteTransversal F (7 * q + s))
    {A₁ A₂ A₃ : Finset V} (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃))
    (hub12 : (A₁ ∩ A₂).card ≤ 4 * q + (s + 1) / 2)
    (hub13 : (A₁ ∩ A₃).card ≤ 4 * q + (s + 1) / 2)
    (hub23 : (A₂ ∩ A₃).card ≤ 4 * q + (s + 1) / 2)
    (hsmall :
      (2 * (A₁ ∩ A₃).card ≤ 6 * q + s ∧ 2 * (A₂ ∩ A₃).card ≤ 6 * q + s ∧
        (A₁ ∩ A₃).card + (A₂ ∩ A₃).card ≤ 5 * q + s) ∨
      (2 * (A₁ ∩ A₂).card ≤ 6 * q + s ∧ 2 * (A₂ ∩ A₃).card ≤ 6 * q + s ∧
        (A₁ ∩ A₂).card + (A₂ ∩ A₃).card ≤ 5 * q + s) ∨
      (2 * (A₁ ∩ A₂).card ≤ 6 * q + s ∧ 2 * (A₁ ∩ A₃).card ≤ 6 * q + s ∧
        (A₁ ∩ A₂).card + (A₁ ∩ A₃).card ≤ 5 * q + s)) : False := by
  have c12 : (A₂ ∩ A₁).card = (A₁ ∩ A₂).card := by rw [Finset.inter_comm]
  have c13 : (A₃ ∩ A₁).card = (A₁ ∩ A₃).card := by rw [Finset.inter_comm]
  have c23 : (A₃ ∩ A₂).card = (A₂ ∩ A₃).card := by rw [Finset.inter_comm]
  by_cases h1 : (A₁ ∩ A₃).card ≤ (A₁ ∩ A₂).card
  · by_cases h2 : (A₂ ∩ A₃).card ≤ (A₁ ∩ A₃).card
    · exact fkw_lemma1_sorted hq hs hu hl hno h₁ h₂ h₃ htrip h1 h2 hub12
        (by rcases hsmall with h | h | h <;> omega) (by rcases hsmall with h | h | h <;> omega)
    · by_cases h3 : (A₂ ∩ A₃).card ≤ (A₁ ∩ A₂).card
      · exact fkw_lemma1_sorted hq hs hu hl hno h₂ h₁ h₃ (fun v hv ↦ htrip v ⟨hv.2.1, hv.1, hv.2.2⟩)
          (by omega) (by omega) (by omega)
          (by rcases hsmall with h | h | h <;> omega) (by rcases hsmall with h | h | h <;> omega)
      · exact fkw_lemma1_sorted hq hs hu hl hno h₂ h₃ h₁ (fun v hv ↦ htrip v ⟨hv.2.2, hv.1, hv.2.1⟩)
          (by omega) (by omega) (by omega)
          (by rcases hsmall with h | h | h <;> omega) (by rcases hsmall with h | h | h <;> omega)
  · by_cases h2 : (A₂ ∩ A₃).card ≤ (A₁ ∩ A₂).card
    · exact fkw_lemma1_sorted hq hs hu hl hno h₁ h₃ h₂ (fun v hv ↦ htrip v ⟨hv.1, hv.2.2, hv.2.1⟩)
        (by omega) (by omega) (by omega)
        (by rcases hsmall with h | h | h <;> omega) (by rcases hsmall with h | h | h <;> omega)
    · by_cases h3 : (A₂ ∩ A₃).card ≤ (A₁ ∩ A₃).card
      · exact fkw_lemma1_sorted hq hs hu hl hno h₃ h₁ h₂ (fun v hv ↦ htrip v ⟨hv.2.1, hv.2.2, hv.1⟩)
          (by omega) (by omega) (by omega)
          (by rcases hsmall with h | h | h <;> omega) (by rcases hsmall with h | h | h <;> omega)
      · exact fkw_lemma1_sorted hq hs hu hl hno h₃ h₂ h₁ (fun v hv ↦ htrip v ⟨hv.2.2, hv.2.1, hv.1⟩)
          (by omega) (by omega) (by omega)
          (by rcases hsmall with h | h | h <;> omega) (by rcases hsmall with h | h | h <;> omega)

/-! ## Main Proof of `Theorem 3` (`f(k, 7) ≤ ⌈7k/8⌉` for `k ≥ 8`) -/

/-- Repaired Case 4 finisher when `4q + ⌈s/2⌉ < |A₁ ∩ A₂|` and `(A₁ ∩ A₃).card, (A₂ ∩ A₃).card ≤ x < q`. -/
private theorem fkw_case4_large {V : Type} {F : Set (Finset V)} {q s x : ℕ}
    (hq : 1 ≤ q) (hs : s ≤ 7) (hx : x < q)
    (hu : ∀ e ∈ F, e.card = 8 * q + s)
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    (hno : ¬ HasFiniteTransversal F (7 * q + s))
    (hmax : ∀ C ∈ F, ∀ D ∈ F, (C ∩ D).card ≤ 4 * q + (s + 1) / 2 → (C ∩ D).card ≤ x)
    {A₁ A₂ A₃ : Finset V} (h₁ : A₁ ∈ F) (h₂ : A₂ ∈ F) (h₃ : A₃ ∈ F)
    (htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃))
    (ha13 : (A₁ ∩ A₃).card ≤ x) (ha23 : (A₂ ∩ A₃).card ≤ x)
    (ha12_lo : 4 * q + (s + 1) / 2 < (A₁ ∩ A₂).card)
    (ha12_hi : (A₁ ∩ A₂).card ≤ (8 * q + s) - (7 * q + s + x) / 2) : False := by
  set r := 8 * q + s
  set T := 7 * q + s
  set A₁₂ := A₁ ∩ A₂
  set A₁₃ := A₁ ∩ A₃
  set A₂₃ := A₂ ∩ A₃
  set a₁₂ := A₁₂.card
  have ha12_def : a₁₂ = (A₁ ∩ A₂).card := rfl
  -- Partition `A₃ = B₁ ∪ B₂ ∪ B₃ ∪ B₄` with `A₁₃ ∪ A₂₃ ⊆ B₁`, `|B₁| = T - a₁₂`,
  -- `|B₂| = 7q - a₁₂` (saturating in `ℕ`), and `B₃, B₄` halving the remainder.
  have h13_23_sub : A₁₃ ∪ A₂₃ ⊆ A₃ :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hc13_23 : (A₁₃ ∪ A₂₃).card ≤ T - a₁₂ :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨B₁, hsub_B1, hB1_A3, hB1card⟩ := exists_superset_card_eq h13_23_sub hc13_23
    (by rw [hu A₃ h₃]; omega)
  have hcA3_B1 : (A₃ \ B₁).card = r - (T - a₁₂) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_A3, hu A₃ h₃, hB1card]
  obtain ⟨B₂, hB2sub, hB2card⟩ := Finset.exists_subset_card_eq
    (s := A₃ \ B₁) (n := 7 * q - a₁₂) (by omega)
  let Rem : Finset V := (A₃ \ B₁) \ B₂
  have hRemcard : Rem.card = r - (T - a₁₂) - (7 * q - a₁₂) := by
    dsimp only [Rem]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB2sub, hcA3_B1, hB2card]
  obtain ⟨B₃, B₄, hRem_cov, hB3card, hB4card⟩ :=
    exists_split_card Rem (Nat.div_le_self Rem.card 2)
  rw [hRemcard] at hB3card hB4card
  obtain ⟨A₄, h₄, hd₄⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₁)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A₅, h₅, hd₅⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₂)
    ((Finset.card_union_le _ _).trans (by omega))
  let C₁ := A₄ ∩ A₁
  let C₂ := A₄ ∩ A₂
  have hC1card : C₁.card ≤ x := by
    apply hmax A₄ h₄ A₁ h₁
    change C₁.card ≤ 4 * q + (s + 1) / 2
    have hsub : C₁ ⊆ A₁ \ A₁₂ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hv).2, fun h12 ↦
        Finset.disjoint_left.mp hd₄ (Finset.mem_union_left _ h12) (Finset.mem_inter.mp hv).1⟩
    have hc : C₁.card ≤ (A₁ \ A₁₂).card := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, hu A₁ h₁] at hc
    omega
  have hC2card : C₂.card ≤ x := by
    apply hmax A₄ h₄ A₂ h₂
    change C₂.card ≤ 4 * q + (s + 1) / 2
    have hsub : C₂ ⊆ A₂ \ A₁₂ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hv).2, fun h12 ↦
        Finset.disjoint_left.mp hd₄ (Finset.mem_union_left _ h12) (Finset.mem_inter.mp hv).1⟩
    have hc : C₂.card ≤ (A₂ \ A₁₂).card := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hu A₂ h₂] at hc
    omega
  have card4 {W₁ W₂ W₃ W₄ : Finset V} :
      (W₁ ∪ W₂ ∪ W₃ ∪ W₄).card ≤ W₁.card + W₂.card + W₃.card + W₄.card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  obtain ⟨A₆, h₆, hd₆⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₃ ∪ A₁₃ ∪ C₂)
    (card4.trans (by omega))
  obtain ⟨A₇, h₇, hd₇⟩ := exists_disjoint_of_not_transversal hno (S := A₁₂ ∪ B₄ ∪ A₂₃ ∪ C₁)
    (card4.trans (by omega))
  obtain ⟨u, w, hhit4, hhit5, hhit6, hhit7, hbr⟩ :=
    good_triple_seven_hit_decomp hl h₁ h₂ h₃ h₄ h₅ h₆ h₇ htrip
  rcases hbr with ⟨hu12, hw3⟩ | ⟨hu13, hw21⟩ | ⟨hu23, hw123⟩
  · by_cases hwB1 : w ∈ B₁
    · rcases hhit4 with hu4 | hw4
      · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_left _ hu12) hu4
      · exact Finset.disjoint_left.mp hd₄ (Finset.mem_union_right _ hwB1) hw4
    · by_cases hwB2 : w ∈ B₂
      · rcases hhit5 with hu5 | hw5
        · exact Finset.disjoint_left.mp hd₅ (Finset.mem_union_left _ hu12) hu5
        · exact Finset.disjoint_left.mp hd₅ (Finset.mem_union_right _ hwB2) hw5
      · have hwRem : w ∈ Rem := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw3, hwB1⟩, hwB2⟩
        rcases Finset.mem_union.mp (hRem_cov hwRem) with hwB3 | hwB4
        · rcases hhit6 with hu6 | hw6
          · exact Finset.disjoint_left.mp hd₆
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu12))) hu6
          · exact Finset.disjoint_left.mp hd₆
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hwB3))) hw6
        · rcases hhit7 with hu7 | hw7
          · exact Finset.disjoint_left.mp hd₇
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu12))) hu7
          · exact Finset.disjoint_left.mp hd₇
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hwB4))) hw7
  · have huB1 : u ∈ B₁ := hsub_B1 (Finset.mem_union_left _ hu13)
    have hwA4 : w ∈ A₄ := by
      rcases hhit4 with hu4 | hw4
      · exact absurd hu4 (Finset.disjoint_left.mp hd₄ (Finset.mem_union_right _ huB1))
      · exact hw4
    have hwC2 : w ∈ C₂ := Finset.mem_inter.mpr ⟨hwA4, (Finset.mem_sdiff.mp hw21).1⟩
    rcases hhit6 with hu6 | hw6
    · exact Finset.disjoint_left.mp hd₆
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu13)) hu6
    · exact Finset.disjoint_left.mp hd₆ (Finset.mem_union_right _ hwC2) hw6
  · have huB1 : u ∈ B₁ := hsub_B1 (Finset.mem_union_right _ hu23)
    have hwA4 : w ∈ A₄ := by
      rcases hhit4 with hu4 | hw4
      · exact absurd hu4 (Finset.disjoint_left.mp hd₄ (Finset.mem_union_right _ huB1))
      · exact hw4
    have hwC1 : w ∈ C₁ := Finset.mem_inter.mpr ⟨hwA4, (Finset.mem_sdiff.mp hw123).1⟩
    rcases hhit7 with hu7 | hw7
    · exact Finset.disjoint_left.mp hd₇
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu23)) hu7
    · exact Finset.disjoint_left.mp hd₇ (Finset.mem_union_right _ hwC1) hw7

/-- **Theorem 3a:** For all `k ≥ 8` and `r ≥ 7`, `IsValidBound k r 2 ((7 * k + 7) / 8)`. -/
theorem isValidBound_ceil_seven_eighth {k r : ℕ} (hk : 8 ≤ k) (hr : 7 ≤ r) :
    IsValidBound k r 2 ((7 * k + 7) / 8) := by
  refine isValidBound_anti_q hr ?_
  intro V F hu hl
  by_contra hno
  set q := k / 8
  set s := k % 8
  have hq : 1 ≤ q := by omega
  have hs : s ≤ 7 := by omega
  have hk_eq : 8 * q + s = k := by omega
  have hT_eq : (7 * k + 7) / 8 = 7 * q + s := by omega
  rw [hT_eq] at hno
  have hu' : ∀ e ∈ F, e.card = 8 * q + s := fun e he ↦ (hu e he).trans hk_eq.symm
  -- Case 1: `∃ A₁ A₃ ∈ F, 2q ≤ |A₁ ∩ A₃| ∧ 2 |A₁ ∩ A₃| ≤ 6q + s`.
  by_cases hC1 : ∃ A₁ ∈ F, ∃ A₃ ∈ F,
      2 * q ≤ (A₁ ∩ A₃).card ∧ 2 * (A₁ ∩ A₃).card ≤ 6 * q + s
  · rcases hC1 with ⟨A₁, h₁, A₃, h₃, hlo, hhi⟩
    set x := (A₁ ∩ A₃).card
    obtain ⟨B₁, h13_B1, hB1_A1, hB1c⟩ := exists_superset_card_eq
      (Finset.inter_subset_left : A₁ ∩ A₃ ⊆ A₁) (m := 4 * q + s / 2)
      (by omega) (by rw [hu' A₁ h₁]; omega)
    obtain ⟨B₃, h13_B3, hB3_A3, hB3c⟩ := exists_superset_card_eq
      (Finset.inter_subset_right : A₁ ∩ A₃ ⊆ A₃) (m := 3 * q + x + (s + 1) / 2)
      (by omega) (by rw [hu' A₃ h₃]; omega)
    have hB13_card : (B₁ ∪ B₃).card ≤ 7 * q + s := by
      have hinter : A₁ ∩ A₃ ⊆ B₁ ∩ B₃ := Finset.subset_inter h13_B1 h13_B3
      have hadd := Finset.card_union_add_card_inter B₁ B₃
      have hle := Finset.card_le_card hinter
      omega
    obtain ⟨A₂, h₂, hd₂⟩ := exists_disjoint_of_not_transversal hno hB13_card
    have htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃) := fun v ⟨hv1, hv2, hv3⟩ ↦
      Finset.disjoint_left.mp hd₂ (Finset.mem_union_left _ (h13_B1 (Finset.mem_inter.mpr ⟨hv1, hv3⟩))) hv2
    have ha12 : (A₁ ∩ A₂).card ≤ 4 * q + (s + 1) / 2 := by
      have hsub : A₁ ∩ A₂ ⊆ A₁ \ B₁ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hv).1, fun hb1 ↦
          Finset.disjoint_left.mp hd₂ (Finset.mem_union_left _ hb1) (Finset.mem_inter.mp hv).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_A1, hu' A₁ h₁, hB1c] at hc
      omega
    have ha23 : (A₂ ∩ A₃).card ≤ 5 * q + s / 2 - x := by
      have hsub : A₂ ∩ A₃ ⊆ A₃ \ B₃ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hv).2, fun hb3 ↦
          Finset.disjoint_left.mp hd₂ (Finset.mem_union_right _ hb3) (Finset.mem_inter.mp hv).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB3_A3, hu' A₃ h₃, hB3c] at hc
      omega
    exact fkw_lemma1 hq hs hu' hl hno h₁ h₂ h₃ htrip ha12 (by omega) (by omega)
      (Or.inl ⟨hhi, by omega, by omega⟩)
  -- Case 2 (repaired threshold): `∃ A₁ A₂ ∈ F, 6q + s < 2 |A₁ ∩ A₂| ∧ |A₁ ∩ A₂| ≤ 4q + ⌈s/2⌉`.
  by_cases hC2 : ∃ A₁ ∈ F, ∃ A₂ ∈ F,
      6 * q + s < 2 * (A₁ ∩ A₂).card ∧ (A₁ ∩ A₂).card ≤ 4 * q + (s + 1) / 2
  · rcases hC2 with ⟨A₁, h₁, A₂, h₂, hlo, hhi⟩
    obtain ⟨B₁, h12_B1, hB1_A1, hB1c⟩ := exists_superset_card_eq
      (Finset.inter_subset_left : A₁ ∩ A₂ ⊆ A₁) (m := 5 * q + (s + 1) / 2)
      (by omega) (by rw [hu' A₁ h₁]; omega)
    obtain ⟨B₂, h12_B2, hB2_A2, hB2c⟩ := exists_superset_card_eq
      (Finset.inter_subset_right : A₁ ∩ A₂ ⊆ A₂) (m := 5 * q + (s + 1) / 2)
      (by omega) (by rw [hu' A₂ h₂]; omega)
    have hB12_card : (B₁ ∪ B₂).card ≤ 7 * q + s := by
      have hinter : A₁ ∩ A₂ ⊆ B₁ ∩ B₂ := Finset.subset_inter h12_B1 h12_B2
      have hadd := Finset.card_union_add_card_inter B₁ B₂
      have hle := Finset.card_le_card hinter
      omega
    obtain ⟨A₃, h₃, hd₃⟩ := exists_disjoint_of_not_transversal hno hB12_card
    have htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃) := fun v ⟨hv1, hv2, hv3⟩ ↦
      Finset.disjoint_left.mp hd₃ (Finset.mem_union_left _ (h12_B1 (Finset.mem_inter.mpr ⟨hv1, hv2⟩))) hv3
    have ha13_ub : (A₁ ∩ A₃).card ≤ 3 * q + s / 2 := by
      have hsub : A₁ ∩ A₃ ⊆ A₁ \ B₁ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hv).1, fun hb1 ↦
          Finset.disjoint_left.mp hd₃ (Finset.mem_union_left _ hb1) (Finset.mem_inter.mp hv).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_A1, hu' A₁ h₁, hB1c] at hc
      omega
    have ha23_ub : (A₂ ∩ A₃).card ≤ 3 * q + s / 2 := by
      have hsub : A₂ ∩ A₃ ⊆ A₂ \ B₂ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hv).1, fun hb2 ↦
          Finset.disjoint_left.mp hd₃ (Finset.mem_union_right _ hb2) (Finset.mem_inter.mp hv).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB2_A2, hu' A₂ h₂, hB2c] at hc
      omega
    have ha13 : (A₁ ∩ A₃).card < 2 * q := by
      by_contra hge; exact hC1 ⟨A₁, h₁, A₃, h₃, by omega, by omega⟩
    have ha23 : (A₂ ∩ A₃).card < 2 * q := by
      by_contra hge; exact hC1 ⟨A₂, h₂, A₃, h₃, by omega, by omega⟩
    exact fkw_lemma1 hq hs hu' hl hno h₁ h₂ h₃ htrip hhi (by omega) (by omega)
      (Or.inl ⟨by omega, by omega, by omega⟩)
  -- Case 3: `∃ A₁ A₂ ∈ F, q ≤ |A₁ ∩ A₂| ∧ |A₁ ∩ A₂| < 2q`.
  by_cases hC3 : ∃ A₁ ∈ F, ∃ A₂ ∈ F,
      q ≤ (A₁ ∩ A₂).card ∧ (A₁ ∩ A₂).card < 2 * q
  · rcases hC3 with ⟨A₁, h₁, A₂, h₂, hlo, hhi⟩
    obtain ⟨B₁, h12_B1, hB1_A1, hB1c⟩ := exists_superset_card_eq
      (Finset.inter_subset_left : A₁ ∩ A₂ ⊆ A₁) (m := 4 * q + s / 2)
      (by omega) (by rw [hu' A₁ h₁]; omega)
    obtain ⟨B₂, h12_B2, hB2_A2, hB2c⟩ := exists_superset_card_eq
      (Finset.inter_subset_right : A₁ ∩ A₂ ⊆ A₂) (m := 4 * q + s / 2)
      (by omega) (by rw [hu' A₂ h₂]; omega)
    have hB12_card : (B₁ ∪ B₂).card ≤ 7 * q + s := by
      have hinter : A₁ ∩ A₂ ⊆ B₁ ∩ B₂ := Finset.subset_inter h12_B1 h12_B2
      have hadd := Finset.card_union_add_card_inter B₁ B₂
      have hle := Finset.card_le_card hinter
      omega
    obtain ⟨A₃, h₃, hd₃⟩ := exists_disjoint_of_not_transversal hno hB12_card
    have htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃) := fun v ⟨hv1, hv2, hv3⟩ ↦
      Finset.disjoint_left.mp hd₃ (Finset.mem_union_left _ (h12_B1 (Finset.mem_inter.mpr ⟨hv1, hv2⟩))) hv3
    have ha13_ub : (A₁ ∩ A₃).card ≤ 4 * q + (s + 1) / 2 := by
      have hsub : A₁ ∩ A₃ ⊆ A₁ \ B₁ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hv).1, fun hb1 ↦
          Finset.disjoint_left.mp hd₃ (Finset.mem_union_left _ hb1) (Finset.mem_inter.mp hv).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_A1, hu' A₁ h₁, hB1c] at hc
      omega
    have ha23_ub : (A₂ ∩ A₃).card ≤ 4 * q + (s + 1) / 2 := by
      have hsub : A₂ ∩ A₃ ⊆ A₂ \ B₂ := fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hv).1, fun hb2 ↦
          Finset.disjoint_left.mp hd₃ (Finset.mem_union_right _ hb2) (Finset.mem_inter.mp hv).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB2_A2, hu' A₂ h₂, hB2c] at hc
      omega
    have ha13 : (A₁ ∩ A₃).card < 2 * q := by
      by_contra hge
      by_cases hmid : 2 * (A₁ ∩ A₃).card ≤ 6 * q + s
      · exact hC1 ⟨A₁, h₁, A₃, h₃, by omega, hmid⟩
      · exact hC2 ⟨A₁, h₁, A₃, h₃, by omega, ha13_ub⟩
    have ha23 : (A₂ ∩ A₃).card < 2 * q := by
      by_contra hge
      by_cases hmid : 2 * (A₂ ∩ A₃).card ≤ 6 * q + s
      · exact hC1 ⟨A₂, h₂, A₃, h₃, by omega, hmid⟩
      · exact hC2 ⟨A₂, h₂, A₃, h₃, by omega, ha23_ub⟩
    exact fkw_lemma1 hq hs hu' hl hno h₁ h₂ h₃ htrip (by omega) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega, by omega⟩)
  -- Case 4: For all `C, D ∈ F`, either `|C ∩ D| > 4q + ⌈s/2⌉` or `|C ∩ D| < q`.
  have hgap : ∀ C ∈ F, ∀ D ∈ F, (C ∩ D).card ≤ 4 * q + (s + 1) / 2 → (C ∩ D).card < q := by
    intro C hC D hD hle
    by_contra hge
    by_cases hlt2 : (C ∩ D).card < 2 * q
    · exact hC3 ⟨C, hC, D, hD, by omega, hlt2⟩
    · by_cases hmid : 2 * (C ∩ D).card ≤ 6 * q + s
      · exact hC1 ⟨C, hC, D, hD, by omega, hmid⟩
      · exact hC2 ⟨C, hC, D, hD, by omega, hle⟩
  let P : ℕ → Prop := fun y ↦ ∃ C ∈ F, ∃ D ∈ F, (C ∩ D).card = y
  have hP_ex : ∃ y₀ ≤ 4 * q + (s + 1) / 2, P y₀ := by
    obtain ⟨C₀, hC₀, _⟩ := exists_disjoint_of_not_transversal hno (S := ∅) (by simp)
    obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq
      (s := C₀) (n := 7 * q + s) (by rw [hu' C₀ hC₀]; omega)
    obtain ⟨D₀, hD₀, hd₀⟩ := exists_disjoint_of_not_transversal hno (S := B₀) (by omega)
    have hsub : C₀ ∩ D₀ ⊆ C₀ \ B₀ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hv).1, fun hb ↦
        Finset.disjoint_left.mp hd₀ hb (Finset.mem_inter.mp hv).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₀sub, hu' C₀ hC₀, hB₀card] at hc
    exact ⟨(C₀ ∩ D₀).card, by omega, C₀, hC₀, D₀, hD₀, rfl⟩
  obtain ⟨x, hx_ub, ⟨A₁, h₁, A₃, h₃, hx_eq⟩, hmaxP⟩ :=
    exists_max_le P (4 * q + (s + 1) / 2) hP_ex
  have hx_lt_q : x < q := hx_eq ▸ hgap A₁ h₁ A₃ h₃ (hx_eq.symm ▸ hx_ub)
  have hmax : ∀ C ∈ F, ∀ D ∈ F, (C ∩ D).card ≤ 4 * q + (s + 1) / 2 → (C ∩ D).card ≤ x :=
    fun C hC D hD hle ↦ hmaxP (C ∩ D).card hle ⟨C, hC, D, hD, rfl⟩
  obtain ⟨B₁, h13_B1, hB1_A1, hB1c⟩ := exists_superset_card_eq
    (Finset.inter_subset_left : A₁ ∩ A₃ ⊆ A₁) (m := (7 * q + s + x + 1) / 2)
    (by omega) (by rw [hu' A₁ h₁]; omega)
  obtain ⟨B₃, h13_B3, hB3_A3, hB3c⟩ := exists_superset_card_eq
    (Finset.inter_subset_right : A₁ ∩ A₃ ⊆ A₃) (m := (7 * q + s + x) / 2)
    (by omega) (by rw [hu' A₃ h₃]; omega)
  have hB13_card : (B₁ ∪ B₃).card ≤ 7 * q + s := by
    have hinter : A₁ ∩ A₃ ⊆ B₁ ∩ B₃ := Finset.subset_inter h13_B1 h13_B3
    have hadd := Finset.card_union_add_card_inter B₁ B₃
    have hle := Finset.card_le_card hinter
    omega
  obtain ⟨A₂, h₂, hd₂⟩ := exists_disjoint_of_not_transversal hno hB13_card
  have htrip : ∀ v : V, ¬ (v ∈ A₁ ∧ v ∈ A₂ ∧ v ∈ A₃) := fun v ⟨hv1, hv2, hv3⟩ ↦
    Finset.disjoint_left.mp hd₂
      (Finset.mem_union_left _ (h13_B1 (Finset.mem_inter.mpr ⟨hv1, hv3⟩))) hv2
  have ha12_hi : (A₁ ∩ A₂).card ≤ (8 * q + s) - (7 * q + s + x + 1) / 2 := by
    have hsub : A₁ ∩ A₂ ⊆ A₁ \ B₁ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hv).1, fun hb1 ↦
        Finset.disjoint_left.mp hd₂ (Finset.mem_union_left _ hb1) (Finset.mem_inter.mp hv).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_A1, hu' A₁ h₁, hB1c] at hc
    omega
  have ha23_hi : (A₂ ∩ A₃).card ≤ (8 * q + s) - (7 * q + s + x) / 2 := by
    have hsub : A₂ ∩ A₃ ⊆ A₃ \ B₃ := fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hv).2, fun hb3 ↦
        Finset.disjoint_left.mp hd₂ (Finset.mem_union_right _ hb3) (Finset.mem_inter.mp hv).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB3_A3, hu' A₃ h₃, hB3c] at hc
    omega
  obtain ⟨_, h12_23_sum, _, _, _, _⟩ :=
    good_triple_sdiff_cards (hu' A₁ h₁) (hu' A₂ h₂) (hu' A₃ h₃) htrip
  -- Either both `(A₁ ∩ A₂).card, (A₂ ∩ A₃).card ≤ 4q + ⌈s/2⌉` (so both `≤ x < q`, handled by
  -- `fkw_lemma1`), or exactly one exceeds `4q + ⌈s/2⌉` (handled by `fkw_case4_large`).
  by_cases ha12_big : 4 * q + (s + 1) / 2 < (A₁ ∩ A₂).card
  · have ha23_le_mid : (A₂ ∩ A₃).card ≤ 4 * q + (s + 1) / 2 := by omega
    have ha23_le_x : (A₂ ∩ A₃).card ≤ x := hmax A₂ h₂ A₃ h₃ ha23_le_mid
    exact fkw_case4_large hq hs hx_lt_q hu' hl hno hmax h₁ h₂ h₃ htrip
      (by omega) ha23_le_x ha12_big (by omega)
  · have ha12_le_x : (A₁ ∩ A₂).card ≤ x := hmax A₁ h₁ A₂ h₂ (by omega)
    by_cases ha23_big : 4 * q + (s + 1) / 2 < (A₂ ∩ A₃).card
    · have ha31 : (A₃ ∩ A₁).card ≤ x := by rw [Finset.inter_comm]; omega
      have ha32_big : 4 * q + (s + 1) / 2 < (A₃ ∩ A₂).card := by
        rw [Finset.inter_comm]; exact ha23_big
      have ha32_hi : (A₃ ∩ A₂).card ≤ (8 * q + s) - (7 * q + s + x) / 2 := by
        rw [Finset.inter_comm]; exact ha23_hi
      exact fkw_case4_large hq hs hx_lt_q hu' hl hno hmax h₃ h₂ h₁
        (fun v hv ↦ htrip v ⟨hv.2.2, hv.2.1, hv.1⟩) ha31
        (by rw [Finset.inter_comm]; exact ha12_le_x) ha32_big ha32_hi
    · have ha23_le_x : (A₂ ∩ A₃).card ≤ x := hmax A₂ h₂ A₃ h₃ (by omega)
      exact fkw_lemma1 hq hs hu' hl hno h₁ h₂ h₃ htrip (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega, by omega⟩)

/-- **Theorem 3b:** For all `k ≥ 8` and `r ≥ 7`, `f(k, r) ≤ ⌈7k/8⌉ = (7 * k + 7) / 8`. -/
theorem f_le_ceil_seven_eighth {k r : ℕ} (hk : 8 ≤ k) (hr : 7 ≤ r) :
    f k r ≤ (7 * k + 7) / 8 :=
  f_le_of_isValidBound (isValidBound_ceil_seven_eighth hk hr)

/-- **New Exact Value (`Corollary 2`):** `f(9, 7) = 8`. -/
theorem f_nine_seven_eq_eight : f 9 7 = 8 := by
  apply le_antisymm
  · simpa using f_le_ceil_seven_eighth (k := 9) (r := 7) (by omega) (by omega)
  · simpa using three_m_add_two_le_f_four_m_add_one 2 (by omega)

/-- **Refutation of Exact Super-Multiplicativity at `k₀ = 5` (`Theorem 4c`):**
`f(8 · 5, 7) ≤ 35 < 40 = 8 · f(5, 7)`. -/
theorem super_mult_counterexample_five : f (8 * 5) 7 < 8 * f 5 7 := by
  change f 40 7 < 8 * f 5 7
  have hle : f 40 7 ≤ 35 := by
    simpa using f_le_ceil_seven_eighth (k := 40) (r := 7) (by omega) (by omega)
  rw [f_five_seven_eq_five]
  omega

/-- **Refutation of Exact Super-Multiplicativity at `k₀ = 9` (`Theorem 4d`):**
`f(8 · 9, 7) ≤ 63 < 64 = 8 · f(9, 7)`. -/
theorem super_mult_counterexample_nine : f (8 * 9) 7 < 8 * f 9 7 := by
  change f 72 7 < 8 * f 9 7
  have hle : f 72 7 ≤ 63 := by
    simpa using f_le_ceil_seven_eighth (k := 72) (r := 7) (by omega) (by omega)
  rw [f_nine_seven_eq_eight]
  omega

/-- **Theorem 5 (`𝔽₂ᵈ` Affine Parity-Code Transversal Barrier):**
Let `X_c ⊆ V` be any finite odd-parity witness set (`∀ e ∈ F, (e ∩ X_c).card % 2 = 1`, as holds
for `X_c = {v ∈ S : (cᵀ H)_v = 1}` whenever `H · 1_e ≡ b (mod 2)` and `cᵀ b ≡ 1 (mod 2)`). Then
`X_c` is automatically a global transversal of `F`, bounding the transversal number of `F` by
`X_c.card`. -/
theorem affine_parity_hypergraph_transversal_le {V : Type} (F : Set (Finset V))
    (Xc : Finset V) (hodd : ∀ e ∈ F, (e ∩ Xc).card % 2 = 1) :
    HasFiniteTransversal F Xc.card := by
  refine ⟨Xc, le_rfl, fun e he ↦ ?_⟩
  have hpos : 0 < (e ∩ Xc).card := by
    have := hodd e he; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩

end Erdos644

end
