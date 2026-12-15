module

public import Erdos644.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Exact Monotonicity in Uniformity (`Theorem 4`)

We prove that `IsValidBound (k + 1) q a b → IsValidBound k q a b` for all `k, q, a, b ∈ ℕ`
(including arbitrary infinite hypergraphs `F : Set (Finset V)`), via the `(b + 1)`-auxiliary-vertex
extension on `V ⊕ Fin (b + 1)`. Consequently:
- `subfamilyTransversalBound k q a ≤ subfamilyTransversalBound (k + 1) q a` for all `k, q, a`;
- `f k r ≤ f (k + 1) r` for all `k` and all `r ≥ 3`;
- `k₁ ≤ k₂ → f k₁ r ≤ f k₂ r`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos644

private def inlEmb (V : Type) (W : Type) : V ↪ V ⊕ W :=
  ⟨Sum.inl, Sum.inl_injective⟩

private noncomputable def liftEdge {V : Type} {n : ℕ} (e : Finset V) (i : Fin n) :
    Finset (V ⊕ Fin n) := by
  classical
  exact insert (Sum.inr i : V ⊕ Fin n) (e.map (inlEmb V (Fin n)))

private noncomputable def projLeft {V : Type} {n : ℕ} (S : Finset (V ⊕ Fin n)) : Finset V :=
  S.preimage Sum.inl Sum.inl_injective.injOn

private theorem card_liftEdge {V : Type} {n : ℕ} (e : Finset V) (i : Fin n) :
    (liftEdge e i).card = e.card + 1 := by
  classical
  simp only [liftEdge]
  have hnot : (Sum.inr i : V ⊕ Fin n) ∉ e.map (inlEmb V (Fin n)) := by
    simp [inlEmb]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map]

private theorem projLeft_liftEdge {V : Type} {n : ℕ} (e : Finset V) (i : Fin n) :
    projLeft (liftEdge e i) = e := by
  classical
  ext v
  simp [projLeft, liftEdge, inlEmb]

private theorem card_projLeft_le {V : Type} {n : ℕ} (S : Finset (V ⊕ Fin n)) :
    (projLeft S).card ≤ S.card := by
  classical
  have hmap : (projLeft S).map (inlEmb V (Fin n)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_map, projLeft, Finset.mem_preimage, inlEmb,
      Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact hv
  simpa using Finset.card_le_card hmap

/-- General monotonicity of valid transversal bounds in uniformity `k`, valid for all `k, q, a, b`
and arbitrary (possibly infinite) hypergraphs. -/
theorem isValidBound_of_succ {k q a b : ℕ} (h : IsValidBound (k + 1) q a b) :
    IsValidBound k q a b := by
  intro V F hu hl
  classical
  let F' : Set (Finset (V ⊕ Fin (b + 1))) :=
    {e' | ∃ e ∈ F, ∃ i : Fin (b + 1), e' = liftEdge e i}
  have hu' : ∀ e' ∈ F', e'.card = k + 1 := by
    rintro e' ⟨e, heF, i, rfl⟩
    rw [card_liftEdge, hu e heF]
  have hl' : ∀ E' : Finset (Finset (V ⊕ Fin (b + 1))),
      (↑E' : Set (Finset (V ⊕ Fin (b + 1)))) ⊆ F' → E'.card ≤ q →
      HasFiniteTransversal (↑E' : Set (Finset (V ⊕ Fin (b + 1)))) a := by
    intro E' hE'F' hE'q
    let E : Finset (Finset V) := E'.image projLeft
    have hEF : (↑E : Set (Finset V)) ⊆ F := by
      intro e he
      simp only [E, Finset.coe_image, Set.mem_image, Finset.mem_coe] at he
      rcases he with ⟨e', he'E', rfl⟩
      rcases hE'F' he'E' with ⟨e₀, he₀F, i, rfl⟩
      simpa [projLeft_liftEdge] using he₀F
    have hEq : E.card ≤ q := Finset.card_image_le.trans hE'q
    obtain ⟨S, hSa, hShit⟩ := hl E hEF hEq
    refine ⟨S.map (inlEmb V (Fin (b + 1))), by simpa using hSa, ?_⟩
    intro e' he'E'
    have hprojE : projLeft e' ∈ E := Finset.mem_image_of_mem projLeft he'E'
    obtain ⟨v, hvS, hvproj⟩ := hShit (projLeft e') hprojE
    refine ⟨Sum.inl v, Finset.mem_map_of_mem _ hvS, ?_⟩
    simpa [projLeft] using hvproj
  obtain ⟨T', hT'b, hT'hit⟩ := h (V ⊕ Fin (b + 1)) F' hu' hl'
  let R : Finset (Fin (b + 1)) := T'.preimage Sum.inr Sum.inr_injective.injOn
  have hRcard : R.card < (Finset.univ : Finset (Fin (b + 1))).card := by
    have hRmap : R.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ T' := by
      intro x hx
      simp only [Finset.mem_map, R, Finset.mem_preimage, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact hi
    have hle : R.card ≤ T'.card := by simpa using Finset.card_le_card hRmap
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : ((Finset.univ : Finset (Fin (b + 1))) \ R).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact (not_le_of_gt hRcard) (Finset.card_le_card hemp)
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_not : (Sum.inr i₀ : V ⊕ Fin (b + 1)) ∉ T' := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, R, Finset.mem_preimage] at hi₀
    exact hi₀
  refine ⟨projLeft T', (card_projLeft_le T').trans hT'b, ?_⟩
  intro e heF
  have he'F' : liftEdge e i₀ ∈ F' := ⟨e, heF, i₀, rfl⟩
  obtain ⟨x, hxT', hxe'⟩ := hT'hit (liftEdge e i₀) he'F'
  rcases x with v | j
  · refine ⟨v, by simpa [projLeft] using hxT', ?_⟩
    simp only [liftEdge, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map,
      inlEmb, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right] at hxe'
    exact hxe'
  · simp only [liftEdge, Finset.mem_insert, Sum.inr.injEq, Finset.mem_map, inlEmb,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false] at hxe'
    subst hxe'
    exact (hi₀_not hxT').elim

/-- Exact monotonicity of `subfamilyTransversalBound` in `k` for all `k, q, a`. -/
theorem subfamilyTransversalBound_mono_k (k q a : ℕ) :
    subfamilyTransversalBound k q a ≤ subfamilyTransversalBound (k + 1) q a := by
  refine le_iInf₂ fun b hb ↦ ?_
  exact subfamilyTransversalBound_le_of_isValidBound (isValidBound_of_succ hb)

/-- Exact monotonicity `f(k, r) ≤ f(k + 1, r)` for all `k ≥ 0` and `r ≥ 3`. -/
theorem f_mono_succ (k : ℕ) {r : ℕ} (hr : 3 ≤ r) : f k r ≤ f (k + 1) r := by
  have hle := subfamilyTransversalBound_mono_k k r 2
  have hfin : subfamilyTransversalBound (k + 1) r 2 ≠ ⊤ :=
    (lt_of_le_of_lt
      (subfamilyTransversalBound_le_of_isValidBound (isValidBound_two_mul (k + 1) r hr))
      (ENat.natCast_lt_top (2 * (k + 1)))).ne
  exact ENat.toNat_le_toNat hle hfin

/-- General monotonicity `k₁ ≤ k₂ → f(k₁, r) ≤ f(k₂, r)` for `r ≥ 3`. -/
theorem f_mono {k₁ k₂ r : ℕ} (hr : 3 ≤ r) (hk : k₁ ≤ k₂) : f k₁ r ≤ f k₂ r := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (f_mono_succ m hr)

end Erdos644

end
