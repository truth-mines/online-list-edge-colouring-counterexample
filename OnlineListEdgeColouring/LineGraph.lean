module

public import OnlineListEdgeColouring.Game
public import OnlineListEdgeColouring.Masks

/-!
# The line graph of `G8`

`lineG8` is the line graph of `G8` with vertex set `Fin 12`: vertex `i` is the edge
`g8Edges[i]`, and two edges are adjacent when they share an end. `lineIso` identifies it with
Mathlib's `G8.lineGraph`, so results about `lineG8` transfer to the edges of `G8`.

* `G8_isRegularOfDegree`: `G8` is cubic.
* `chromaticIndex_G8`: `χ'(G8) = 3`.
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open SimpleGraph Finset

/-- Edge `i` of `G8`, in the order of `g8Edges`. -/
def g8Edge (i : Fin 12) : Fin 8 × Fin 8 := g8Edges.getD i (0, 0)

/-- Two edges of `G8` share an end. -/
def g8Meet (i j : Fin 12) : Prop :=
  (g8Edge i).1 = (g8Edge j).1 ∨ (g8Edge i).1 = (g8Edge j).2 ∨
    (g8Edge i).2 = (g8Edge j).1 ∨ (g8Edge i).2 = (g8Edge j).2

/-- The line graph of `G8` on `Fin 12`. -/
def lineG8 : SimpleGraph (Fin 12) where
  Adj i j := i ≠ j ∧ g8Meet i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, by unfold g8Meet at *; tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel lineG8.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (_ ∨ _ ∨ _ ∨ _)))

theorem G8_isRegularOfDegree : G8.IsRegularOfDegree 3 := by
  intro v
  revert v
  decide

theorem g8Edge_adj (i : Fin 12) : G8.Adj (g8Edge i).1 (g8Edge i).2 := by
  revert i
  decide

/-- Edge `i` of `G8` as an element of `G8.edgeSet`. -/
def edgeOf (i : Fin 12) : G8.edgeSet :=
  ⟨s((g8Edge i).1, (g8Edge i).2), (mem_edgeSet _).2 (g8Edge_adj i)⟩

theorem edgeOf_injective : Function.Injective edgeOf := by
  intro i j h
  have key : ∀ i j : Fin 12,
      s((g8Edge i).1, (g8Edge i).2) = s((g8Edge j).1, (g8Edge j).2) → i = j := by decide
  exact key i j (congrArg Subtype.val h)

theorem edgeOf_surjective : Function.Surjective edgeOf := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have key : ∀ a b : Fin 8, G8.Adj a b →
        ∃ i : Fin 12, s((g8Edge i).1, (g8Edge i).2) = s(a, b) := by decide
    obtain ⟨i, hi⟩ := key a b he
    exact ⟨i, Subtype.ext hi⟩

theorem lineGraph_adj_edgeOf (i j : Fin 12) :
    G8.lineGraph.Adj (edgeOf i) (edgeOf j) ↔ lineG8.Adj i j := by
  rw [lineGraph_adj_iff_exists]
  have key : ∀ i j : Fin 12, (s((g8Edge i).1, (g8Edge i).2) ≠ s((g8Edge j).1, (g8Edge j).2) ∧
      ∃ v : Fin 8, v ∈ s((g8Edge i).1, (g8Edge i).2) ∧ v ∈ s((g8Edge j).1, (g8Edge j).2)) ↔
      lineG8.Adj i j := by decide
  rw [← key i j, Ne, Subtype.ext_iff]
  simp only [edgeOf]

/-- `lineG8` is the line graph of `G8`. -/
noncomputable def lineIso : lineG8 ≃g G8.lineGraph where
  toEquiv := Equiv.ofBijective edgeOf ⟨edgeOf_injective, edgeOf_surjective⟩
  map_rel_iff' := fun {i j} => lineGraph_adj_edgeOf i j

/-- Neighbourhoods in `lineG8` as bit masks. -/
def lineNb (v : ℕ) : ℕ :=
  [78, 149, 291, 113, 170, 284, 2569, 1554, 3108, 3264, 2944, 1856].getD v 0

theorem testBit_lineNb (v w : Fin 12) : (lineNb v).testBit w = decide (lineG8.Adj v w) := by
  revert v w
  decide

/-- A proper 3-colouring of the edges of `G8`. -/
def threeColouring : lineG8.Coloring (Fin 3) :=
  Coloring.mk (fun v => ([0, 1, 2, 1, 2, 0, 2, 0, 1, 1, 2, 0] : List (Fin 3)).getD v 0)
    (by intro v w; revert v w; decide)

/-- `χ'(G8) = 3`. -/
theorem chromaticIndex_G8 : chromaticIndex G8 = 3 := by
  unfold chromaticIndex
  apply le_antisymm
  · have : G8.lineGraph.Colorable 3 :=
      Colorable.of_hom lineIso.symm.toEmbedding.toHom ⟨threeColouring⟩
    exact this.chromaticNumber_le
  · have hnot : ¬G8.lineGraph.Colorable 2 := by
      rintro hc
      obtain ⟨c⟩ := Colorable.of_hom lineIso.toEmbedding.toHom hc
      have h01 := c.valid (show lineG8.Adj 0 1 by decide)
      have h02 := c.valid (show lineG8.Adj 0 2 by decide)
      have h12 := c.valid (show lineG8.Adj 1 2 by decide)
      have key : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
      exact key _ _ _ h01 h02 h12
    have hlt : (2 : ℕ∞) < G8.lineGraph.chromaticNumber := by
      rw [lt_iff_not_ge]
      exact fun h => hnot (chromaticNumber_le_iff_colorable.1 h)
    exact Order.add_one_le_of_lt hlt

end OnlineListEdgeColouring
