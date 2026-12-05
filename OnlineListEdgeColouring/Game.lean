module

public import OnlineListEdgeColouring.ChallengeDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# General facts about list colouring and the paint game

* `paintable_iff`: one round of the game, with Painter's answer as an `∃`.
* `Paintable.mono`: Painter still wins with fewer uncoloured vertices and more tokens.
* `paintable_of_kernels`: the kernel method (Bondy–Boppana–Siegel, on-line form). If every edge
  is an arc of a digraph `D` in at least one direction, every vertex set `U` has a kernel in `D[U]`,
  and each uncoloured vertex holds more tokens than it has out-neighbours among the uncoloured
  vertices, then Painter wins: Painter answers each mark with a kernel of the marked set.
* `IsChoosable.of_iso`, `Paintable.of_iso`, `IsPaintable.of_iso`: invariance under isomorphism.
* `IsChoosable.mono`, `IsPaintable.mono`: monotonicity in the number of colours or tokens.
* `IsPaintable.isChoosable`: a `k`-paintable graph is `k`-choosable, so `χ_ℓ ≤ χ_P`.
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open SimpleGraph Finset

variable {V : Type*} {H : SimpleGraph V}

/-- Choosability does not decrease when the lists get longer. -/
theorem IsChoosable.mono {k k' : ℕ} (h : IsChoosable H k) (hk : k ≤ k') : IsChoosable H k' :=
  fun α L hL => h α L fun x => hk.trans (hL x)

/-- Choosability is invariant under isomorphism. -/
theorem IsChoosable.of_iso {V' : Type*} {H' : SimpleGraph V'} (e : H ≃g H') {k : ℕ}
    (h : IsChoosable H k) : IsChoosable H' k := by
  intro α L hL
  obtain ⟨c, hcL, hc⟩ := h α (fun x => L (e x)) fun x => hL _
  refine ⟨fun y => c (e.symm y), fun y => by simpa using hcL (e.symm y), fun y y' hyy' => ?_⟩
  exact hc (by simpa using e.symm.map_rel_iff.2 hyy')

variable [DecidableEq V]

/-- One round of the paint game, with Painter's answer as an `∃`. -/
theorem paintable_iff {W : Finset V} {t : V → ℕ} :
    Paintable H W t ↔ (∀ v ∈ W, 1 ≤ t v) ∧ ∀ U ⊆ W, U.Nonempty → ∃ I ⊆ U,
      H.IsIndepSet (I : Set V) ∧ Paintable H (W \ I) (fun v => if v ∈ U then t v - 1 else t v) := by
  constructor
  · intro h
    cases h with
    | intro _ _ hpos f hsub hind hwin =>
      exact ⟨hpos, fun U hU hne => ⟨f U, hsub U hU hne, hind U hU hne, hwin U hU hne⟩⟩
  · rintro ⟨hpos, h⟩
    classical
    let f : Finset V → Finset V := fun U =>
      if hU : U ⊆ W ∧ U.Nonempty then (h U hU.1 hU.2).choose else ∅
    have hf : ∀ U (hU : U ⊆ W) (hne : U.Nonempty), f U = (h U hU hne).choose :=
      fun U hU hne => by simp only [f, hU, hne, and_self, dite_true]
    refine Paintable.intro W t hpos f (fun U hU hne => ?_) (fun U hU hne => ?_)
      (fun U hU hne => ?_) <;> rw [hf U hU hne]
    · exact (h U hU hne).choose_spec.1
    · exact (h U hU hne).choose_spec.2.1
    · exact (h U hU hne).choose_spec.2.2

/-- Painter still wins with a subset of the uncoloured vertices and at least as many tokens on
each of them. -/
theorem Paintable.mono {W : Finset V} {t : V → ℕ} (h : Paintable H W t) :
    ∀ {W' : Finset V} {t' : V → ℕ}, W' ⊆ W → (∀ v ∈ W', t v ≤ t' v) → Paintable H W' t' := by
  induction h with
  | intro W t hpos f hsub hind hwin ih =>
    intro W' t' hW ht
    refine Paintable.intro W' t' (fun v hv => (hpos v (hW hv)).trans (ht v hv)) f
      (fun U hU hne => hsub U (hU.trans hW) hne) (fun U hU hne => hind U (hU.trans hW) hne) ?_
    intro U hU hne
    refine ih U (hU.trans hW) hne (sdiff_subset_sdiff hW le_rfl) (fun v hv => ?_)
    have := ht v (mem_sdiff.1 hv).1
    show (if v ∈ U then t v - 1 else t v) ≤ (if v ∈ U then t' v - 1 else t' v)
    split_ifs <;> omega

/-- The kernel method for the paint game. -/
theorem paintable_of_kernels (D : V → V → Prop) [DecidableRel D]
    (hcover : ∀ u v, H.Adj u v → D u v ∨ D v u)
    (hker : ∀ U : Finset V, ∃ K ⊆ U, (∀ u ∈ K, ∀ v ∈ K, ¬D u v) ∧
      ∀ v ∈ U, v ∉ K → ∃ w ∈ K, D v w) :
    ∀ (W : Finset V) (t : V → ℕ), (∀ v ∈ W, (W.filter (D v)).card < t v) → Paintable H W t := by
  classical
  intro W t ht
  induction hn : ∑ v ∈ W, t v using Nat.strong_induction_on generalizing W t with
  | _ n ih =>
    subst hn
    choose K hKU hKind hKabs using hker
    refine Paintable.intro W t (fun v hv => by have := ht v hv; omega) K (fun U _ _ => hKU U)
      (fun U _ _ u hu v hv _ huv => ?_) (fun U hU hne => ?_)
    · rcases hcover u v huv with h | h
      · exact hKind U u hu v hv h
      · exact hKind U v hv u hu h
    · -- the kernel is not empty: any marked vertex is in it or has an out-neighbour in it
      obtain ⟨x, hx⟩ := hne
      have hKne : (K U).Nonempty := by
        by_cases hxK : x ∈ K U
        · exact ⟨x, hxK⟩
        · obtain ⟨w, hw, _⟩ := hKabs U x hx hxK
          exact ⟨w, hw⟩
      obtain ⟨k, hk⟩ := hKne
      have hkW : k ∈ W := hU (hKU U hk)
      refine ih _ ?_ _ _ ?_ rfl
      · calc ∑ v ∈ W \ K U, (if v ∈ U then t v - 1 else t v)
            ≤ ∑ v ∈ W \ K U, t v := sum_le_sum fun v _ => by split_ifs <;> omega
          _ < ∑ v ∈ W, t v := by
            have hsplit := sum_sdiff (f := t) (inter_subset_left : W ∩ K U ⊆ W)
            have hsd : W \ (W ∩ K U) = W \ K U := by ext; simp
            rw [hsd] at hsplit
            have hpos : 0 < ∑ v ∈ W ∩ K U, t v := by
              have hk' : k ∈ W ∩ K U := mem_inter.2 ⟨hkW, hk⟩
              have := ht k hkW
              exact lt_of_lt_of_le (by omega) (single_le_sum (fun _ _ => Nat.zero_le _) hk')
            omega
      · intro v hv
        obtain ⟨hvW, hvK⟩ := mem_sdiff.1 hv
        have hsub : (W \ K U).filter (D v) ⊆ W.filter (D v) :=
          filter_subset_filter _ sdiff_subset
        have hvt := ht v hvW
        by_cases hvU : v ∈ U
        · obtain ⟨w, hwK, hvw⟩ := hKabs U v hvU hvK
          have hwW : w ∈ W := hU (hKU U hwK)
          have hlt : ((W \ K U).filter (D v)).card < (W.filter (D v)).card := by
            refine card_lt_card ⟨hsub, fun hss => ?_⟩
            have := hss (mem_filter.2 ⟨hwW, hvw⟩)
            exact (mem_sdiff.1 (mem_filter.1 this).1).2 hwK
          simp only [hvU, ite_true]
          omega
        · simp only [hvU, ite_false]
          exact lt_of_le_of_lt (card_le_card hsub) hvt

variable {V' : Type*} [DecidableEq V'] {H' : SimpleGraph V'}

/-- The paint game is invariant under isomorphism. -/
theorem Paintable.of_iso (e : H ≃g H') {W : Finset V} {t : V → ℕ} (h : Paintable H W t) :
    Paintable H' (W.map e.toEquiv.toEmbedding) (fun y => t (e.symm y)) := by
  have memW : ∀ {S : Finset V} {y : V'}, y ∈ S.map e.toEquiv.toEmbedding ↔ e.symm y ∈ S :=
    fun {S y} => by rw [mem_map_equiv]; rfl
  induction h with
  | intro W t hpos f hsub hind hwin ih =>
    let pull : Finset V' → Finset V := fun U => U.map e.symm.toEquiv.toEmbedding
    have memP : ∀ {U : Finset V'} {x : V}, x ∈ pull U ↔ e x ∈ U := fun {U x} => by
      simp only [pull, mem_map_equiv]; rfl
    have hpull : ∀ {U : Finset V'}, U ⊆ W.map e.toEquiv.toEmbedding → pull U ⊆ W :=
      fun hU x hx => by simpa using memW.1 (hU (memP.1 hx))
    have hpull_ne : ∀ {U : Finset V'}, U.Nonempty → (pull U).Nonempty := fun h => h.map
    refine Paintable.intro _ _ (fun y hy => hpos _ (memW.1 hy))
      (fun U => (f (pull U)).map e.toEquiv.toEmbedding)
      (fun U hU hne y hy => ?_) (fun U hU hne y hy z hz hyz hadj => ?_) (fun U hU hne => ?_)
    · have := memP.1 (hsub _ (hpull hU) (hpull_ne hne) (memW.1 hy))
      simpa using this
    · refine hind _ (hpull hU) (hpull_ne hne) (memW.1 hy) (memW.1 hz)
        (fun h => hyz (by simpa using congrArg e h)) ?_
      simpa using e.symm.map_rel_iff.2 hadj
    · refine (ih (pull U) (hpull hU) (hpull_ne hne)).mono (fun y hy => ?_) (fun y _ => ?_)
      · rw [mem_sdiff, memW, memW] at hy
        rw [memW, mem_sdiff]
        exact hy
      · have : e.symm y ∈ pull U ↔ y ∈ U := by rw [memP]; simp
        simp only [this]
        exact le_rfl

/-- Paintability is invariant under isomorphism. -/
theorem IsPaintable.of_iso [Fintype V] [Fintype V'] (e : H ≃g H') {k : ℕ} (h : IsPaintable H k) :
    IsPaintable H' k := by
  have := Paintable.of_iso e h
  unfold IsPaintable
  rwa [map_univ_equiv] at this

/-- Painter's winning strategy colours from lists: offering a colour `a` is the move of Lister
that marks the uncoloured vertices whose lists contain `a`. -/
theorem Paintable.exists_listColouring {W : Finset V} {t : V → ℕ} (h : Paintable H W t)
    {α : Type*} [DecidableEq α] [Nonempty α] (L : V → Finset α)
    (hL : ∀ v ∈ W, t v ≤ (L v).card) :
    ∃ c : V → α, (∀ v ∈ W, c v ∈ L v) ∧ ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → c u ≠ c v := by
  induction h generalizing L with
  | intro W t hpos f hsub hind hwin ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
    obtain ⟨a, ha⟩ : (L v₀).Nonempty :=
      card_pos.1 (Nat.lt_of_lt_of_le (hpos v₀ hv₀) (hL v₀ hv₀))
    have hUW : W.filter (fun v => a ∈ L v) ⊆ W := filter_subset _ _
    have hUne : (W.filter fun v => a ∈ L v).Nonempty := ⟨v₀, mem_filter.2 ⟨hv₀, ha⟩⟩
    obtain ⟨c', hc'L, hc'⟩ := ih _ hUW hUne (fun v => (L v).erase a) fun v hv => by
      obtain ⟨hvW, -⟩ := mem_sdiff.1 hv
      by_cases hvU : v ∈ W.filter fun v => a ∈ L v
      · simp only [hvU, ite_true]
        rw [card_erase_of_mem (mem_filter.1 hvU).2]
        have := hL v hvW
        omega
      · simp only [hvU, ite_false]
        rw [erase_eq_of_notMem fun ha => hvU (mem_filter.2 ⟨hvW, ha⟩)]
        exact hL v hvW
    set I := f (W.filter fun v => a ∈ L v)
    have hrest : ∀ v ∈ W, v ∉ I → c' v ∈ (L v).erase a := fun v hv hvI =>
      hc'L v (mem_sdiff.2 ⟨hv, hvI⟩)
    refine ⟨fun v => if v ∈ I then a else c' v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · by_cases hvI : v ∈ I
      · simp only [hvI, ite_true]
        exact (mem_filter.1 (hsub _ hUW hUne hvI)).2
      · simp only [hvI, ite_false]
        exact mem_of_mem_erase (hrest v hv hvI)
    · by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I <;> simp only [huI, hvI, ite_true, ite_false]
      · exact absurd huv (hind _ hUW hUne huI hvI (H.ne_of_adj huv))
      · exact fun h => ne_of_mem_erase (hrest v hv hvI) h.symm
      · exact ne_of_mem_erase (hrest u hu huI)
      · exact hc' u (mem_sdiff.2 ⟨hu, huI⟩) v (mem_sdiff.2 ⟨hv, hvI⟩) huv

/-- A `k`-paintable graph is `k`-choosable. -/
theorem IsPaintable.isChoosable [Fintype V] {k : ℕ} (h : IsPaintable H k) :
    IsChoosable H k := by
  intro α L hL
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    have hk : 1 ≤ k := (paintable_iff.1 h).1 v (mem_univ v)
    obtain ⟨a, -⟩ := card_pos.1 (Nat.lt_of_lt_of_le hk (hL v))
    have : Nonempty α := ⟨a⟩
    obtain ⟨c, hcL, hc⟩ := Paintable.exists_listColouring h L fun v _ => hL v
    exact ⟨c, fun v => hcL v (mem_univ v), fun u v huv => hc u (mem_univ u) v (mem_univ v) huv⟩
  · exact ⟨fun v => (hV ⟨v⟩).elim, fun v => (hV ⟨v⟩).elim, fun u => (hV ⟨u⟩).elim⟩

/-- Paintability does not decrease with more tokens. -/
theorem IsPaintable.mono [Fintype V] {k k' : ℕ} (h : IsPaintable H k) (hk : k ≤ k') :
    IsPaintable H k' :=
  Paintable.mono h le_rfl fun _ _ => hk

end OnlineListEdgeColouring
