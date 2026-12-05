module

public import OnlineListEdgeColouring.Nullstellensatz
public import OnlineListEdgeColouring.LineGraph

/-!
# `L(G8)` is 3-choosable

The coefficient of `∏ x_v²` in the graph polynomial of `L(G8)` is zero, so the Alon–Tarsi
theorem alone does not apply. We use a reduction in the spirit of Dvořák (`arXiv:2301.06571`).

Fix lists of three colours and a colour `a`; let `S` be the set of vertices whose lists contain `a`.
A *witness* is an independent set `I` and exponents `d` on `L(G8) - I` with `d v ≤ 2`, a nonzero
coefficient at `x^d`, and `d v ≤ 1` on the vertices of `S` next to `I`. If `I ⊆ S`, colour `I`
with `a`, delete `a` from the lists of the neighbours of `I`, and colour the rest by the
Alon–Tarsi lemma (`colourable_of_witness`).

The 64 witnesses of `g8Witnesses` leave only ten possible sets `S` (`g8Classes`): the eight
triangles of `L(G8)` formed by the edges at a vertex of `G8`, the triangle `t₁t₂t₃`, and that
triangle with its three pendant edges. So in a list assignment without a proper colouring, every
colour class is one of these ten sets, and counting the colours of each list gives twelve linear
equations for the numbers of colours with each class. They have six solutions, and each comes with
an explicit colouring (`isChoosable_lineG8_three`).
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open Finset

/-- The edges of `lineG8`, as pairs `(u, v)` with `u < v`, grouped by the vertex of `G8` they
share. -/
def lineEdges : List (Fin 12 × Fin 12) := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (0, 6), (3, 6), (1, 4), (1, 7), (4, 7), (2, 5), (2, 8), (5, 8), (6, 9), (6, 11), (9, 11), (7, 9), (7, 10), (9, 10), (8, 10), (8, 11), (10, 11)]

theorem lineEdges_spec :
    ∀ u v : Fin 12, lineG8.Adj u v → (u, v) ∈ lineEdges ∨ (v, u) ∈ lineEdges := by
  decide

/-- The edges of `lineG8` with no end in the vertex set with mask `I`. -/
def edgesAvoiding (I : ℕ) : List (Fin 12 × Fin 12) :=
  lineEdges.filter fun e => !I.testBit e.1 && !I.testBit e.2

/-- A Nullstellensatz witness: the independent set `I` (a mask), the exponents `d`, and the mask
`cap` of the neighbours of `I` with exponent `2`. -/
structure Witness where
  /-- The vertices coloured first, all with the same colour. -/
  I : ℕ
  /-- The exponents, `d[v]` for vertex `v`. -/
  d : List ℕ
  /-- The neighbours of `I` with exponent `2`. -/
  cap : ℕ

/-- The exponent of vertex `v`. -/
def Witness.exps (w : Witness) (v : Fin 12) : ℕ := w.d.getD v 0

/-- `v` has a neighbour in the vertex set with mask `I`. -/
def nearI (I v : ℕ) : Bool := I &&& lineNb v != 0

/-- The checks on a witness: `I` is independent and has exponent `0`, every exponent is at most
`2`, `cap` contains every neighbour of `I` with exponent `2`, the exponents add up to the number
of edges of `lineG8 - I`, and the coefficient is not zero. -/
def Witness.valid (w : Witness) : Bool :=
  (List.range 12).all (fun v => !w.I.testBit v || (w.I &&& lineNb v == 0 && w.d.getD v 0 == 0)) &&
    (List.range 12).all (fun v => decide (w.d.getD v 0 ≤ 2) &&
      (!(nearI w.I v && w.d.getD v 0 == 2) || w.cap.testBit v)) &&
    decide (∑ v : Fin 12, w.exps v = (edgesAvoiding w.I).length) &&
    decide (coeffRec (edgesAvoiding w.I) w.exps ≠ 0)

/-- The witness rules out the colour class with mask `S`: `I ⊆ S` and `S` avoids `cap`. -/
def Witness.rulesOut (w : Witness) (S : ℕ) : Bool :=
  w.I &&& S == w.I && S &&& w.cap == 0

/-- One step of the reduction: a valid witness that rules out the class of colour `a` gives a
proper colouring from the lists. -/
theorem colourable_of_witness {α : Type} (L : Fin 12 → Finset α) (hL : ∀ v, 3 ≤ (L v).card)
    (a : α) (w : Witness) (hw : w.valid = true)
    (hI : ∀ v : Fin 12, w.I.testBit v = true → a ∈ L v)
    (hcap : ∀ v : Fin 12, a ∈ L v → w.cap.testBit v = false) :
    ∃ c : Fin 12 → α, (∀ v, c v ∈ L v) ∧ ∀ ⦃u v⦄, lineG8.Adj u v → c u ≠ c v := by
  classical
  simp only [Witness.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw
  obtain ⟨⟨⟨hIind, hd⟩, hsum⟩, hcoeff⟩ := hw
  -- an injection of the colours into `ℤ`
  set C := univ.biUnion L with hC
  have hLC : ∀ v, L v ⊆ C := fun v c hc => mem_biUnion.2 ⟨v, mem_univ _, hc⟩
  let φ : α → ℤ := fun c => if h : c ∈ C then ((C.equivFin ⟨c, h⟩ : ℕ) : ℤ) else -1
  have hφ : Set.InjOn φ C := by
    intro c hc c' hc' h
    simp only [mem_coe] at hc hc'
    simp only [φ, hc, hc', dite_true, Nat.cast_inj] at h
    exact congrArg Subtype.val (C.equivFin.injective (Fin.ext h))
  have hφL : ∀ v, Set.InjOn φ (L v) := fun v => hφ.mono (by simpa using hLC v)
  have haC : ∀ v : Fin 12, w.I.testBit v = true → a ∈ C := fun v hv => hLC v (hI v hv)
  -- the lists for the rest of the graph
  let S : Fin 12 → Finset ℤ := fun v =>
    if w.I.testBit v then {φ a} else if nearI w.I v then ((L v).erase a).image φ
    else (L v).image φ
  have hS : ∀ v, w.exps v < (S v).card := by
    intro v
    have hdv := (hd v v.2).1
    simp only [Witness.exps]
    by_cases hIv : w.I.testBit v = true
    · have := (hIind v v.2).resolve_left (by simpa using hIv)
      simp only [S, hIv, ite_true, card_singleton]
      omega
    · simp only [S, hIv, Bool.false_eq_true, ite_false]
      have hLv := hL v
      by_cases hn : nearI w.I v = true
      · simp only [hn, ite_true]
        rw [card_image_of_injOn ((hφL v).mono (by simp))]
        by_cases ha : a ∈ L v
        · rw [card_erase_of_mem ha]
          have hnd : w.d.getD v 0 ≠ 2 := by
            intro h2
            have := (hd v v.2).2
            rw [hcap v ha, h2] at this
            simp [hn] at this
          omega
        · rw [erase_eq_of_notMem ha]; omega
      · simp only [Bool.not_eq_true] at hn
        simp only [hn, Bool.false_eq_true, ite_false]
        rw [card_image_of_injOn (hφL v)]
        omega
  obtain ⟨x, hxS, hxne⟩ := exists_ne_of_coeffRec hcoeff hsum S hS
  -- read the colours back
  have hpick : ∀ v, ∃ c ∈ L v, φ c = x v := by
    intro v
    have := hxS v
    simp only [S] at this
    split_ifs at this with h1 h2
    · exact ⟨a, hI v h1, (mem_singleton.1 this).symm⟩
    · obtain ⟨c, hc, hcx⟩ := mem_image.1 this
      exact ⟨c, mem_of_mem_erase hc, hcx⟩
    · obtain ⟨c, hc, hcx⟩ := mem_image.1 this
      exact ⟨c, hc, hcx⟩
  choose c hcL hcx using hpick
  refine ⟨c, hcL, fun u v huv hcuv => ?_⟩
  have hxuv : x u = x v := by rw [← hcx u, ← hcx v, hcuv]
  -- a vertex of `I` and its neighbour outside `I` get different values
  have key : ∀ u v : Fin 12, lineG8.Adj u v → w.I.testBit u = true → w.I.testBit v = false →
      x u ≠ x v := by
    intro u v huv hu hv hx
    have hnear : nearI w.I v = true := by
      simp only [nearI, bne_iff_ne, ne_eq]
      intro h0
      have := congrArg (fun m => m.testBit u) h0
      simp only [Nat.testBit_and, testBit_lineNb, hu, Bool.true_and, Nat.zero_testBit,
        decide_eq_false_iff_not] at this
      exact this huv.symm
    have hxu := hxS u
    have hxv := hxS v
    simp only [S, hu, hv, hnear, ite_true, Bool.false_eq_true, ite_false] at hxu hxv
    rw [mem_singleton.1 hxu] at hx
    obtain ⟨c', hc', hc'x⟩ := mem_image.1 hxv
    obtain ⟨hc'a, hc'L⟩ := mem_erase.1 hc'
    exact hc'a (hφ (hLC v hc'L) (haC u hu) (hc'x.trans hx.symm))
  cases hu : w.I.testBit u <;> cases hv : w.I.testBit v
  · -- both outside `I`: the edge is a factor of the polynomial
    have hmem : ∀ e, e ∈ lineEdges → (e = (u, v) ∨ e = (v, u)) → e ∈ edgesAvoiding w.I := by
      intro e he hev
      simp only [edgesAvoiding, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
      rcases hev with rfl | rfl
      · exact ⟨he, hu, hv⟩
      · exact ⟨he, hv, hu⟩
    rcases lineEdges_spec u v huv with h | h
    · exact hxne _ (hmem _ h (Or.inl rfl)) hxuv
    · exact hxne _ (hmem _ h (Or.inr rfl)) hxuv.symm
  · exact key v u huv.symm hv hu hxuv.symm
  · exact key u v huv hu hv hxuv
  · -- both in `I`: impossible, `I` is independent
    have := (hIind u u.2).resolve_left (by simp [hu])
    have h0 := congrArg (fun m => m.testBit v) this.1
    simp only [Nat.testBit_and, testBit_lineNb, hv, Bool.true_and, Nat.zero_testBit,
      decide_eq_false_iff_not] at h0
    exact h0 huv

/-- The ten colour classes that no witness rules out, as masks: the edges at `u₁`, `u₂`, `w₁`,
`w₂`, `w₃`, `t₂`, `t₁`, `t₃`, the triangle `t₁t₂t₃`, and the triangle with its pendant edges. -/
def g8Classes : List ℕ := [7, 56, 73, 146, 292, 1664, 2624, 3328, 3584, 4032]

/-- Class `j` as a vertex set. -/
def g8Class (j : Fin 10) : Finset (Fin 12) := ofMask (g8Classes.getD j 0)

/-- The classes through vertex `v`. -/
def classesAt (v : Fin 12) : Finset (Fin 10) := univ.filter fun j => v ∈ g8Class j

/-- The witnesses (`I`, exponents, `cap`) (64 triples `(I, d, cap)` ruling out all non-admissible nonempty colour classes). -/
def g8Witnesses : List Witness := [
  ⟨1, [0, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2], 10⟩,
  ⟨2, [2, 0, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2], 17⟩,
  ⟨8, [1, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2, 2], 96⟩,
  ⟨16, [2, 1, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2], 136⟩,
  ⟨32, [2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2], 272⟩,
  ⟨64, [2, 2, 2, 1, 2, 2, 0, 2, 2, 2, 2, 1], 513⟩,
  ⟨256, [2, 2, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2], 2052⟩,
  ⟨128, [2, 2, 2, 2, 1, 2, 2, 0, 2, 1, 2, 2], 1026⟩,
  ⟨1108, [1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1], 0⟩,
  ⟨1, [0, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2], 12⟩,
  ⟨4, [2, 1, 0, 2, 2, 1, 2, 2, 2, 2, 2, 2], 257⟩,
  ⟨778, [1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1], 0⟩,
  ⟨128, [2, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 2], 528⟩,
  ⟨17, [0, 2, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2], 130⟩,
  ⟨34, [1, 0, 2, 1, 1, 0, 2, 1, 2, 2, 2, 2], 260⟩,
  ⟨12, [1, 2, 0, 0, 2, 1, 1, 2, 1, 2, 2, 2], 18⟩,
  ⟨256, [2, 2, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1], 1056⟩,
  ⟨2209, [0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0], 0⟩,
  ⟨10, [1, 0, 2, 0, 1, 2, 1, 1, 2, 2, 2, 2], 36⟩,
  ⟨64, [1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 2, 2], 2056⟩,
  ⟨32, [2, 2, 2, 1, 2, 0, 2, 2, 1, 2, 2, 2], 20⟩,
  ⟨16, [2, 2, 2, 1, 0, 2, 2, 1, 2, 2, 2, 2], 34⟩,
  ⟨10, [1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2], 192⟩,
  ⟨12, [1, 1, 0, 0, 1, 2, 1, 2, 2, 2, 2, 2], 288⟩,
  ⟨17, [0, 1, 1, 2, 0, 1, 2, 1, 2, 2, 2, 2], 72⟩,
  ⟨20, [2, 2, 0, 1, 0, 1, 2, 1, 1, 2, 2, 2], 3⟩,
  ⟨34, [1, 0, 1, 1, 2, 0, 2, 2, 1, 2, 2, 2], 144⟩,
  ⟨34, [2, 0, 1, 2, 1, 0, 2, 1, 1, 2, 2, 2], 9⟩,
  ⟨160, [2, 2, 2, 1, 1, 0, 2, 0, 2, 1, 1, 2], 262⟩,
  ⟨768, [2, 2, 1, 2, 2, 2, 2, 1, 0, 0, 1, 1], 96⟩,
  ⟨140, [1, 1, 0, 0, 1, 1, 2, 0, 1, 2, 1, 2], 576⟩,
  ⟨520, [1, 2, 2, 0, 2, 2, 1, 2, 2, 0, 1, 1], 176⟩,
  ⟨512, [2, 2, 2, 2, 1, 2, 2, 2, 2, 0, 2, 1], 1216⟩,
  ⟨1024, [2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1], 896⟩,
  ⟨1028, [2, 2, 0, 2, 2, 1, 2, 2, 1, 1, 0, 1], 131⟩,
  ⟨2048, [2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 0], 1792⟩,
  ⟨2176, [2, 1, 2, 2, 2, 2, 1, 0, 2, 1, 1, 0], 272⟩,
  ⟨264, [2, 2, 2, 0, 1, 1, 2, 2, 0, 2, 1, 1], 69⟩,
  ⟨80, [2, 2, 2, 1, 0, 1, 0, 2, 2, 1, 2, 1], 131⟩,
  ⟨258, [1, 0, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1], 176⟩,
  ⟨98, [1, 0, 1, 1, 1, 0, 0, 2, 1, 2, 2, 1], 640⟩,
  ⟨513, [0, 1, 1, 2, 2, 2, 2, 1, 2, 0, 1, 2], 2120⟩,
  ⟨1026, [2, 0, 2, 2, 1, 2, 2, 1, 2, 1, 0, 1], 261⟩,
  ⟨2208, [2, 2, 1, 2, 1, 0, 1, 0, 1, 1, 1, 0], 10⟩,
  ⟨136, [1, 2, 2, 0, 2, 2, 1, 0, 2, 1, 1, 2], 50⟩,
  ⟨529, [0, 1, 1, 1, 0, 1, 2, 1, 2, 0, 1, 2], 2112⟩,
  ⟨4, [2, 1, 0, 2, 2, 2, 2, 2, 1, 2, 2, 2], 33⟩,
  ⟨68, [1, 1, 0, 2, 2, 2, 0, 2, 2, 1, 2, 1], 296⟩,
  ⟨84, [1, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 2], 2304⟩,
  ⟨66, [2, 0, 2, 2, 1, 2, 0, 1, 2, 1, 2, 1], 13⟩,
  ⟨512, [2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 1, 2], 2240⟩,
  ⟨514, [2, 0, 2, 2, 1, 2, 2, 1, 2, 0, 1, 1], 69⟩,
  ⟨1088, [2, 2, 2, 1, 2, 2, 0, 2, 1, 1, 0, 1], 129⟩,
  ⟨20, [1, 1, 0, 1, 0, 1, 2, 2, 2, 2, 2, 2], 384⟩,
  ⟨68, [2, 2, 0, 2, 2, 1, 0, 2, 1, 1, 2, 1], 11⟩,
  ⟨84, [1, 1, 0, 1, 0, 1, 0, 1, 1, 2, 2, 2], 2560⟩,
  ⟨132, [2, 2, 0, 2, 2, 1, 2, 0, 1, 1, 1, 2], 19⟩,
  ⟨257, [0, 2, 2, 1, 2, 2, 1, 2, 0, 2, 1, 1], 38⟩,
  ⟨258, [2, 0, 2, 2, 1, 2, 2, 1, 0, 2, 1, 1], 37⟩,
  ⟨513, [0, 1, 1, 2, 2, 2, 2, 2, 2, 0, 1, 1], 200⟩,
  ⟨520, [2, 2, 2, 0, 1, 1, 2, 2, 2, 0, 1, 1], 193⟩,
  ⟨769, [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1], 40⟩,
  ⟨776, [2, 2, 2, 0, 1, 1, 1, 1, 0, 0, 1, 1], 5⟩,
  ⟨2048, [2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 0], 1600⟩]

theorem g8Witnesses_valid : g8Witnesses.all Witness.valid = true := by
  decide +kernel

theorem g8Classes_cover : allBelow (fun S => S == 0 || g8Classes.contains S ||
    g8Witnesses.any fun w => w.rulesOut S) (2 ^ 12) = true := by
  decide +kernel

/-- In a list assignment without a proper colouring, the class of every colour that is used is
one of the ten sets. -/
theorem exists_class {α : Type} [DecidableEq α] (L : Fin 12 → Finset α) (hL : ∀ v, 3 ≤ (L v).card)
    (hbad : ¬∃ c : Fin 12 → α, (∀ v, c v ∈ L v) ∧ ∀ ⦃u v⦄, lineG8.Adj u v → c u ≠ c v)
    (a : α) (v₀ : Fin 12) (hv₀ : a ∈ L v₀) :
    ∃ j, univ.filter (fun v => a ∈ L v) = g8Class j := by
  obtain ⟨m, hm, hmS⟩ := exists_ofMask (univ.filter fun v => a ∈ L v)
  have hc := of_allBelow g8Classes_cover m hm
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true] at hc
  rcases hc with (h0 | hcls) | ⟨w, hw, hrules⟩
  · subst h0
    have : v₀ ∈ (ofMask 0 : Finset (Fin 12)) := by rw [hmS]; simpa using hv₀
    simp at this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcls
    refine ⟨⟨i, by simpa [g8Classes] using hi⟩, ?_⟩
    rw [← hmS, g8Class, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · exfalso
    apply hbad
    simp only [Witness.rulesOut, Bool.and_eq_true, beq_iff_eq] at hrules
    refine colourable_of_witness L hL a w (List.all_eq_true.1 g8Witnesses_valid w hw)
      (fun v hv => ?_) (fun v hav => ?_)
    · have h1 : (w.I &&& m).testBit v = true := by rw [hrules.1]; exact hv
      rw [Nat.testBit_and, Bool.and_eq_true] at h1
      have : v ∈ (ofMask m : Finset (Fin 12)) := by simpa using h1.2
      rw [hmS] at this
      simpa using this
    · have hvm : m.testBit v = true := by
        have : v ∈ (ofMask m : Finset (Fin 12)) := by rw [hmS]; simpa using hav
        simpa using this
      have h1 := congrArg (fun k => k.testBit v) hrules.2
      simp only [Nat.testBit_and, hvm, Bool.true_and, Nat.zero_testBit] at h1
      exact h1

/-- The twelve counting equations have six solutions, and each has a pattern colouring: vertex
`v` takes the `k`-th colour of class `j`, where `(j, k) = p v`. -/
theorem exists_pattern (n : Fin 10 → ℕ) (hcount : ∀ v, 3 = ∑ j ∈ classesAt v, n j) :
    ∃ p : Fin 12 → Fin 10 × ℕ, (∀ v, v ∈ g8Class (p v).1) ∧ (∀ v, (p v).2 < n (p v).1) ∧
      ∀ u v, lineG8.Adj u v → p u ≠ p v := by
  have e0 := hcount 0
  rw [show classesAt 0 = {0, 2} by decide +kernel] at e0
  simp only [sum_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true] at e0
  have e1 := hcount 1
  rw [show classesAt 1 = {0, 3} by decide +kernel] at e1
  simp only [sum_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true] at e1
  have e2 := hcount 2
  rw [show classesAt 2 = {0, 4} by decide +kernel] at e2
  simp only [sum_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true] at e2
  have e3 := hcount 3
  rw [show classesAt 3 = {1, 2} by decide +kernel] at e3
  simp only [sum_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true] at e3
  have e4 := hcount 4
  rw [show classesAt 4 = {1, 3} by decide +kernel] at e4
  simp only [sum_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true] at e4
  have e5 := hcount 5
  rw [show classesAt 5 = {1, 4} by decide +kernel] at e5
  simp only [sum_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true] at e5
  have e6 := hcount 6
  rw [show classesAt 6 = {2, 6, 9} by decide +kernel] at e6
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_self,
    not_false_eq_true] at e6
  have e7 := hcount 7
  rw [show classesAt 7 = {3, 5, 9} by decide +kernel] at e7
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_self,
    not_false_eq_true] at e7
  have e8 := hcount 8
  rw [show classesAt 8 = {4, 7, 9} by decide +kernel] at e8
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_self,
    not_false_eq_true] at e8
  have e9 := hcount 9
  rw [show classesAt 9 = {5, 6, 8, 9} by decide +kernel] at e9
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_self,
    not_false_eq_true] at e9
  have e10 := hcount 10
  rw [show classesAt 10 = {5, 7, 8, 9} by decide +kernel] at e10
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_self,
    not_false_eq_true] at e10
  have e11 := hcount 11
  rw [show classesAt 11 = {6, 7, 8, 9} by decide +kernel] at e11
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_self,
    not_false_eq_true] at e11
  rcases (by omega : n 0 = 0 ∨ n 0 = 1 ∨ n 0 = 2 ∨ n 0 = 3) with h0 | h0 | h0 | h0
  · have h9 : n 9 = 0 := by omega
    exact ⟨fun v => ([(2, 0), (3, 0), (4, 0), (2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (4, 2), (8, 0), (8, 1), (8, 2)] : List (Fin 10 × ℕ)).getD v (0, 0),
        by decide +kernel, by intro v; fin_cases v <;> simp <;> omega, by decide +kernel⟩
  · rcases (by omega : n 9 = 0 ∨ n 9 = 1) with h9 | h9
    · exact ⟨fun v => ([(0, 0), (3, 0), (4, 0), (2, 0), (1, 0), (4, 1), (2, 1), (3, 1), (7, 0), (5, 0), (8, 0), (6, 0)] : List (Fin 10 × ℕ)).getD v (0, 0),
          by decide +kernel, by intro v; fin_cases v <;> simp <;> omega, by decide +kernel⟩
    · exact ⟨fun v => ([(0, 0), (3, 0), (4, 0), (2, 0), (1, 0), (4, 1), (2, 1), (3, 1), (9, 0), (9, 0), (8, 0), (8, 1)] : List (Fin 10 × ℕ)).getD v (0, 0),
          by decide +kernel, by intro v; fin_cases v <;> simp <;> omega, by decide +kernel⟩
  · rcases (by omega : n 9 = 1 ∨ n 9 = 2) with h9 | h9
    · exact ⟨fun v => ([(0, 0), (0, 1), (4, 0), (1, 0), (3, 0), (1, 1), (2, 0), (5, 0), (9, 0), (9, 0), (7, 0), (6, 0)] : List (Fin 10 × ℕ)).getD v (0, 0),
          by decide +kernel, by intro v; fin_cases v <;> simp <;> omega, by decide +kernel⟩
    · exact ⟨fun v => ([(0, 0), (0, 1), (4, 0), (1, 0), (3, 0), (1, 1), (2, 0), (9, 0), (9, 1), (9, 1), (8, 0), (9, 0)] : List (Fin 10 × ℕ)).getD v (0, 0),
          by decide +kernel, by intro v; fin_cases v <;> simp <;> omega, by decide +kernel⟩
  · have h9 : n 9 = 3 := by omega
    exact ⟨fun v => ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (9, 0), (9, 1), (9, 2), (9, 2), (9, 0), (9, 1)] : List (Fin 10 × ℕ)).getD v (0, 0),
        by decide +kernel, by intro v; fin_cases v <;> simp <;> omega, by decide +kernel⟩

/-- `L(G8)` is 3-choosable. -/
theorem isChoosable_lineG8_three : IsChoosable lineG8 3 := by
  intro α L hL
  classical
  -- shrink the lists to exactly three colours
  choose L' hL'sub hL'card using fun v => exists_subset_card_eq (hL v)
  suffices h : ∃ c : Fin 12 → α, (∀ v, c v ∈ L' v) ∧ ∀ ⦃u v⦄, lineG8.Adj u v → c u ≠ c v by
    obtain ⟨c, hc, hp⟩ := h
    exact ⟨c, fun v => hL'sub v (hc v), hp⟩
  by_contra hbad
  have hL' : ∀ v, 3 ≤ (L' v).card := fun v => (hL'card v).ge
  -- the class of each colour
  set C := univ.biUnion L' with hC
  have hLC : ∀ v, L' v ⊆ C := fun v c hc => mem_biUnion.2 ⟨v, mem_univ _, hc⟩
  have hcls : ∀ a ∈ C, ∃ j, univ.filter (fun v => a ∈ L' v) = g8Class j := by
    intro a ha
    obtain ⟨v, -, hv⟩ := mem_biUnion.1 ha
    exact exists_class L' hL' hbad a v hv
  let idx : α → Fin 10 := fun a =>
    if h : ∃ j, univ.filter (fun v => a ∈ L' v) = g8Class j then h.choose else 0
  have hidx : ∀ a ∈ C, univ.filter (fun v => a ∈ L' v) = g8Class (idx a) := by
    intro a ha
    simp only [idx, hcls a ha, dite_true]
    exact (hcls a ha).choose_spec
  have hmemL : ∀ a ∈ C, ∀ v, a ∈ L' v ↔ v ∈ g8Class (idx a) := by
    intro a ha v
    rw [← hidx a ha]
    simp
  -- the colours of each class, and their numbers
  let Cj : Fin 10 → Finset α := fun j => C.filter fun a => idx a = j
  obtain ⟨n, hn⟩ : ∃ n : Fin 10 → ℕ, n = fun j => (Cj j).card := ⟨_, rfl⟩
  have hcount : ∀ v, 3 = ∑ j ∈ classesAt v, n j := by
    intro v
    rw [← hL'card v, hn]
    have hunion : L' v = (classesAt v).biUnion Cj := by
      ext a
      simp only [mem_biUnion, classesAt, mem_filter, mem_univ, true_and, Cj]
      constructor
      · intro ha
        exact ⟨idx a, (hmemL a (hLC v ha) v).1 ha, hLC v ha, rfl⟩
      · rintro ⟨j, hj, haC, rfl⟩
        exact (hmemL a haC v).2 hj
    rw [hunion, card_biUnion]
    intro i _ j _ hij
    exact disjoint_filter.2 fun a _ hi hj => hij (hi.symm.trans hj)
  -- a colouring from a pattern: vertex `v` takes the `k`-th colour of class `j`
  obtain ⟨a₀⟩ : Nonempty α := by
    obtain ⟨a, _⟩ := card_pos.1 (by rw [hL'card 0]; norm_num : 0 < (L' 0).card)
    exact ⟨a⟩
  let pick : Fin 10 → ℕ → α := fun j k =>
    if h : k < (Cj j).card then ((Cj j).equivFin.symm ⟨k, h⟩ : α) else a₀
  have hpick : ∀ j k, k < (Cj j).card → pick j k ∈ Cj j := by
    intro j k hk
    simp only [pick, hk, dite_true]
    exact Subtype.mem _
  have hpick_inj : ∀ j k k', k < (Cj j).card → k' < (Cj j).card → pick j k = pick j k' →
      k = k' := by
    intro j k k' hk hk' h
    simp only [pick, hk, hk', dite_true] at h
    have := (Cj j).equivFin.symm.injective (Subtype.ext h)
    simpa using congrArg Fin.val this
  have pattern : ∀ p : Fin 12 → Fin 10 × ℕ, (∀ v, v ∈ g8Class (p v).1) →
      (∀ v, (p v).2 < n (p v).1) → (∀ u v, lineG8.Adj u v → p u ≠ p v) → False := by
    intro p hmem hlt hprop
    rw [hn] at hlt
    apply hbad
    refine ⟨fun v => pick (p v).1 (p v).2, fun v => ?_, fun u v huv heq => ?_⟩
    · have h := hpick _ _ (hlt v)
      simp only [Cj, mem_filter] at h
      rw [hmemL _ h.1, h.2]
      exact hmem v
    · apply hprop u v huv
      have hu := hpick _ _ (hlt u)
      have hv := hpick _ _ (hlt v)
      simp only [Cj, mem_filter] at hu hv
      have hj : (p u).1 = (p v).1 := by
        rw [← hu.2, ← hv.2]
        exact congrArg idx heq
      have hlt' : (p v).2 < (Cj (p u).1).card := by rw [hj]; exact hlt v
      have hk : (p u).2 = (p v).2 := by
        refine hpick_inj (p u).1 _ _ (hlt u) hlt' ?_
        have : pick (p v).1 (p v).2 = pick (p u).1 (p v).2 := by rw [hj]
        exact heq.trans this
      exact Prod.ext hj hk
  obtain ⟨p, hmem, hlt, hprop⟩ := exists_pattern n hcount
  exact pattern p hmem hlt hprop

end OnlineListEdgeColouring
