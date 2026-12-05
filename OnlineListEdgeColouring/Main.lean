module

public import OnlineListEdgeColouring.Choosability
public import OnlineListEdgeColouring.ListerCertificate
public import OnlineListEdgeColouring.KernelOrientation

/-!
# `χ'(G8) = χ'_ℓ(G8) = 3 < 4 = χ'_P(G8)`

The graph `G8` (`K_{3,3}` with one vertex truncated) is cubic and has a proper 3-edge-colouring
(`chromaticIndex_G8`). It is 3-edge-choosable (`isEdgeChoosable_G8_three`) but not edge
3-paintable (`not_isEdgePaintable_G8_three`), and it is edge 4-paintable
(`isEdgePaintable_G8_four`). So `χ'_P(G8) = 4 > 3 = χ'(G8)`, which disproves Schauz's On-line List
Edge Coloring Conjecture (`not_onlineListEdgeColouringConjecture`).

The proofs work on `lineG8`, a copy of `G8.lineGraph` on `Fin 12`, and transfer along the
isomorphism `lineIso`.
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open SimpleGraph

/-- `G8` is 3-edge-choosable. -/
theorem isEdgeChoosable_G8_three : IsEdgeChoosable G8 3 :=
  isChoosable_lineG8_three.of_iso lineIso

/-- `G8` is not 2-edge-choosable: three edges at a vertex need three colours. -/
theorem not_isEdgeChoosable_G8_two : ¬IsEdgeChoosable G8 2 := by
  intro h
  obtain ⟨c, -, hc⟩ := IsChoosable.of_iso lineIso.symm h (Fin 2) (fun _ => Finset.univ)
    fun _ => by simp
  have key : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
  exact key _ _ _ (hc (show lineG8.Adj 0 1 by decide)) (hc (show lineG8.Adj 0 2 by decide))
    (hc (show lineG8.Adj 1 2 by decide))

/-- `χ'_ℓ(G8) = 3`. -/
theorem listChromaticIndex_G8 : listChromaticIndex G8 = 3 := by
  unfold listChromaticIndex listChromaticNumber
  refine le_antisymm (Nat.sInf_le isEdgeChoosable_G8_three) (le_csInf ⟨3, isEdgeChoosable_G8_three⟩
    fun k hk => ?_)
  by_contra hlt
  exact not_isEdgeChoosable_G8_two (IsChoosable.mono hk (by omega))

/-- `G8` is not edge 3-paintable: Lister wins the paint game on its line graph with three tokens
on every edge. -/
theorem not_isEdgePaintable_G8_three : ¬IsEdgePaintable G8 3 :=
  fun h => not_isPaintable_lineG8_three (IsPaintable.of_iso lineIso.symm h)

/-- `G8` is edge 4-paintable. -/
theorem isEdgePaintable_G8_four : IsEdgePaintable G8 4 :=
  IsPaintable.of_iso lineIso isPaintable_lineG8_four

/-- `χ'_P(G8) = 4`. -/
theorem paintChromaticIndex_G8 : paintChromaticIndex G8 = 4 := by
  unfold paintChromaticIndex paintNumber
  refine le_antisymm (Nat.sInf_le isEdgePaintable_G8_four) (le_csInf ⟨4, isEdgePaintable_G8_four⟩
    fun k hk => ?_)
  by_contra hlt
  exact not_isEdgePaintable_G8_three (IsPaintable.mono hk (by omega))

/-- Schauz's On-line List Edge Coloring Conjecture is false: `χ'_P(G8) = 4 ≠ 3 = χ'(G8)`. -/
theorem not_onlineListEdgeColouringConjecture : ¬OnlineListEdgeColouringConjecture := by
  intro h
  have h8 := h (Fin 8) G8
  rw [paintChromaticIndex_G8, chromaticIndex_G8] at h8
  exact absurd h8 (by decide)

/-- The separation on `G8`: a cubic graph with `χ'(G8) = χ'_ℓ(G8) = 3 < 4 = χ'_P(G8)`. -/
theorem G8_separation :
    G8.IsRegularOfDegree 3 ∧ chromaticIndex G8 = 3 ∧ listChromaticIndex G8 = 3 ∧
      paintChromaticIndex G8 = 4 :=
  ⟨G8_isRegularOfDegree, chromaticIndex_G8, listChromaticIndex_G8, paintChromaticIndex_G8⟩

end OnlineListEdgeColouring
