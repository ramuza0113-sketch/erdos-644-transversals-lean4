module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Tactic.Push

/-!
# Core Definitions and Foundational Bounds for Erdős Problem 644

This module formalizes the exact hypergraph local-to-global transversal definitions
matching `FormalConjectures` (`Hypergraph.subfamilyTransversalBound k r 2`), together
with foundational upper bounds and witness principles.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos644

universe u

/-- A family `F` of finite subsets of `V` has a transversal (hitting set) of size at most `b`. -/
def HasFiniteTransversal {V : Type u} (F : Set (Finset V)) (b : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ b ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

/-- `IsValidBound k q a b` states that every `k`-uniform hypergraph `F` in which every
subfamily of size at most `q` has a transversal of size at most `a` admits a global
transversal of size at most `b`. -/
def IsValidBound (k q a b : ℕ) : Prop :=
  ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ q →
      HasFiniteTransversal (↑E : Set (Finset V)) a) →
    HasFiniteTransversal F b

/-- Exact match to `Hypergraph.subfamilyTransversalBound k q a` in `FormalConjectures`. -/
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : IsValidBound k q a b), (b : ℕ∞)

/-- The integer extremal function `f(k, r) = f(k, r, 2)` of Erdős Problem 644. -/
noncomputable abbrev f (k r : ℕ) : ℕ :=
  (subfamilyTransversalBound k r 2).toNat

theorem isValidBound_mono_b {k q a b₁ b₂ : ℕ} (h : b₁ ≤ b₂) (hb : IsValidBound k q a b₁) :
    IsValidBound k q a b₂ := by
  intro V F hu hl
  obtain ⟨S, hS, hhit⟩ := hb V F hu hl
  exact ⟨S, hS.trans h, hhit⟩

theorem isValidBound_anti_q {k q₁ q₂ a b : ℕ} (h : q₁ ≤ q₂) (hq : IsValidBound k q₁ a b) :
    IsValidBound k q₂ a b := by
  intro V F hu hl
  exact hq V F hu (fun E hEF hEq ↦ hl E hEF (hEq.trans h))

theorem subfamilyTransversalBound_le_of_isValidBound {k q a b : ℕ} (hb : IsValidBound k q a b) :
    subfamilyTransversalBound k q a ≤ (b : ℕ∞) :=
  iInf₂_le b hb

theorem le_subfamilyTransversalBound_of_witness {k q a b : ℕ}
    (V : Type) (F : Set (Finset V))
    (hu : ∀ e ∈ F, e.card = k)
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ q →
      HasFiniteTransversal (↑E : Set (Finset V)) a)
    (hno : ∀ b' < b, ¬ HasFiniteTransversal F b') :
    (b : ℕ∞) ≤ subfamilyTransversalBound k q a := by
  refine le_iInf₂ fun b' hb' ↦ ?_
  by_contra hlt
  have hlt' : b' < b := by
    by_contra hge
    have hEq : b + (b' - b) = b' := by omega
    apply hlt
    rw [← hEq, Nat.cast_add]
    exact le_self_add
  exact hno b' hlt' (hb' V F hu hl)

/-- No three pairwise disjoint edges can occur in a family with property `(r, 2)` for `r ≥ 3`. -/
theorem no_three_pairwise_disjoint {V : Type} {F : Set (Finset V)} {r : ℕ} (hr : 3 ≤ r)
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ r →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    {e₁ e₂ e₃ : Finset V} (h₁ : e₁ ∈ F) (h₂ : e₂ ∈ F) (h₃ : e₃ ∈ F)
    (hd₁₂ : Disjoint e₁ e₂) (hd₁₃ : Disjoint e₁ e₃) (hd₂₃ : Disjoint e₂ e₃) : False := by
  classical
  have hsub : (↑({e₁, e₂, e₃} : Finset (Finset V)) : Set (Finset V)) ⊆ F := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({e₁, e₂, e₃} : Finset (Finset V)).card ≤ r :=
    Finset.card_le_three.trans hr
  obtain ⟨S, hS, hhit⟩ := hl {e₁, e₂, e₃} hsub hcard
  obtain ⟨x, hxS, hx₁⟩ := hhit e₁ (by simp)
  obtain ⟨y, hyS, hy₂⟩ := hhit e₂ (by simp)
  obtain ⟨z, hzS, hz₃⟩ := hhit e₃ (by simp)
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hd₁₂ hx₁ (h.symm ▸ hy₂)
  have hxz : x ≠ z := fun h ↦ Finset.disjoint_left.mp hd₁₃ hx₁ (h.symm ▸ hz₃)
  have hyz : y ≠ z := fun h ↦ Finset.disjoint_left.mp hd₂₃ hy₂ (h.symm ▸ hz₃)
  have h3 : ({x, y, z} : Finset V) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card h3
  simp [hxy, hxz, hyz] at hc
  omega

/-- Elementary upper bound: for `r ≥ 3`, `IsValidBound k r 2 (2 * k)`. -/
theorem isValidBound_two_mul (k r : ℕ) (hr : 3 ≤ r) : IsValidBound k r 2 (2 * k) := by
  intro V F hu hl
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨e, he⟩ := hF
    by_cases hall : ∀ g ∈ F, ¬ Disjoint e g
    · refine ⟨e, by rw [hu e he]; omega, fun g hg ↦ ?_⟩
      exact Finset.not_disjoint_iff.mp (hall g hg)
    · push Not at hall
      obtain ⟨g, hg, heg⟩ := hall
      refine ⟨e ∪ g, (Finset.card_union_le e g).trans (by rw [hu e he, hu g hg]; omega), ?_⟩
      intro w hw
      by_contra hmiss
      push Not at hmiss
      have hew : Disjoint e w := Finset.disjoint_left.mpr fun x hxe hxw ↦
        hmiss x (Finset.mem_union_left g hxe) hxw
      have hgw : Disjoint g w := Finset.disjoint_left.mpr fun x hxg hxw ↦
        hmiss x (Finset.mem_union_right e hxg) hxw
      exact no_three_pairwise_disjoint hr hl he hg hw heg hew hgw
  · exact ⟨∅, by simp, fun e he ↦ (hF ⟨e, he⟩).elim⟩

theorem f_le_of_isValidBound {k r b : ℕ} (hb : IsValidBound k r 2 b) :
    f k r ≤ b := by
  have hle : subfamilyTransversalBound k r 2 ≤ (b : ℕ∞) :=
    subfamilyTransversalBound_le_of_isValidBound hb
  exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top b)).trans (by simp)

theorem le_f_of_witness {k r b : ℕ} (hr : 3 ≤ r)
    (V : Type) (F : Set (Finset V))
    (hu : ∀ e ∈ F, e.card = k)
    (hl : ∀ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F → E.card ≤ r →
      HasFiniteTransversal (↑E : Set (Finset V)) 2)
    (hno : ∀ b' < b, ¬ HasFiniteTransversal F b') :
    b ≤ f k r := by
  have hle := le_subfamilyTransversalBound_of_witness V F hu hl hno
  have hfin : subfamilyTransversalBound k r 2 < ⊤ :=
    lt_of_le_of_lt (subfamilyTransversalBound_le_of_isValidBound (isValidBound_two_mul k r hr))
      (ENat.natCast_lt_top (2 * k))
  have h1 := ENat.toNat_le_toNat hle hfin.ne
  simpa using h1

end Erdos644

end
