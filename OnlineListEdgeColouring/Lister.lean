module

public import OnlineListEdgeColouring.Game
public import OnlineListEdgeColouring.Masks

/-!
# Checking a winning strategy for Lister

A graph `H` on `Fin n` is given to the checker by neighbourhood masks `nb` with
`(nb v).testBit w = decide (H.Adj v w)`. A position of the paint game is a list `tok` of token
counts: vertex `v` is uncoloured when `tok[v] ≠ 0`, and then holds `tok[v]` tokens.

A certificate is a list of entries, one per position. An entry with `mark = true` says that Lister
marks the vertex set `X`. The checker runs through every independent set `I ⊆ X` that Painter
could colour. Either a vertex of `X \ I` gives up its last token, or Painter could as well have
coloured a larger set `J ⊇ I` and the position after `J` has an entry. An entry with
`mark = false` says that Lister wins on the subposition with uncoloured set `X`; that subposition
must have an entry. Every entry points to positions with fewer tokens in total.

`not_paintable_of_check`: if every entry passes, Painter loses from every position that has an
entry.
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open Finset

variable {n : ℕ}

/-- The token count of vertex `v` in the position `tok`. -/
def tokOf (tok : List ℕ) (v : Fin n) : ℕ := tok.getD v 0

/-- The uncoloured vertices of the position `tok`. -/
def wOf (tok : List ℕ) : Finset (Fin n) := univ.filter fun v => tokOf tok v ≠ 0

/-- `forallIndep nb X p vs acc` checks `p (acc ||| I)` for every set `I` of vertices from `vs` that
lie in `X` and form, together with `acc`, an independent set. -/
def forallIndep (nb : ℕ → ℕ) (X : ℕ) (p : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], acc => p acc
  | v :: vs, acc => forallIndep nb X p vs acc &&
      (!(X.testBit v && (acc &&& nb v == 0)) || forallIndep nb X p vs (acc ||| 2 ^ v))

/-- Greedily add vertices of `X` to `I` while it stays independent. -/
def extendIndep (nb : ℕ → ℕ) (n X I : ℕ) : ℕ :=
  (List.range n).foldl (fun J v => if X.testBit v && (J &&& nb v == 0) then J ||| 2 ^ v else J) I

/-- The position after Lister marks `X` and Painter colours `J`. -/
def nextTok (n : ℕ) (tok : List ℕ) (X J : ℕ) : List ℕ :=
  (List.range n).map fun v =>
    if J.testBit v then 0 else if X.testBit v then tok.getD v 0 - 1 else tok.getD v 0

/-- The subposition with uncoloured set `X`. -/
def restrictTok (n : ℕ) (tok : List ℕ) (X : ℕ) : List ℕ :=
  (List.range n).map fun v => if X.testBit v then tok.getD v 0 else 0

/-- An entry of a Lister certificate. -/
structure ListerEntry where
  /-- The position. -/
  tok : List ℕ
  /-- `true`: Lister marks `X`; `false`: Lister wins on the subposition with uncoloured set `X`. -/
  mark : Bool
  /-- The marked set, or the uncoloured set of the subposition. -/
  X : ℕ

/-- The check of one entry against the list `keys` of certified positions. -/
def checkEntry (n : ℕ) (nb : ℕ → ℕ) (keys : List (List ℕ)) (e : ListerEntry) : Bool :=
  e.X != 0 && decide (e.X < 2 ^ n) &&
    (List.range n).all (fun v => !e.X.testBit v || e.tok.getD v 0 != 0) &&
    if e.mark then
      forallIndep nb e.X (fun I =>
        (List.range n).any (fun v => e.X.testBit v && !I.testBit v && decide (e.tok.getD v 0 ≤ 1)) ||
          (keys.contains (nextTok n e.tok e.X (extendIndep nb n e.X I)) &&
            decide ((nextTok n e.tok e.X (extendIndep nb n e.X I)).sum < e.tok.sum)))
        (List.range n) 0
    else
      keys.contains (restrictTok n e.tok e.X) && decide ((restrictTok n e.tok e.X).sum < e.tok.sum)

theorem forallIndep_sound {nb : ℕ → ℕ} {X : ℕ} {p : ℕ → Bool} :
    ∀ (vs : List ℕ) (acc I : ℕ), forallIndep nb X p vs acc = true →
      (∀ i, I.testBit i = true → i ∈ vs ∧ X.testBit i = true) →
      (∀ i j, (acc ||| I).testBit i = true → (acc ||| I).testBit j = true →
        (nb i).testBit j = false) →
      p (acc ||| I) = true := by
  intro vs
  induction vs with
  | nil =>
    intro acc I h hI _
    have : I = 0 := Nat.eq_of_testBit_eq fun i => by
      cases hi : I.testBit i
      · simp
      · exact absurd (hI i hi).1 (by simp)
    subst this
    simpa [forallIndep] using h
  | cons v vs ih =>
    intro acc I h hI hind
    simp only [forallIndep, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases hv : I.testBit v with
    | false =>
      refine ih acc I h.1 (fun i hi => ?_) hind
      obtain ⟨hmem, hX⟩ := hI i hi
      refine ⟨?_, hX⟩
      rcases List.mem_cons.1 hmem with rfl | hmem
      · rw [hv] at hi; exact absurd hi (by simp)
      · exact hmem
    | true =>
      have hsplit : (acc ||| 2 ^ v) ||| (I ^^^ 2 ^ v) = acc ||| I := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hiv : v = i
        · subst hiv; simp [hv]
        · simp [hiv]
      have hcond : (X.testBit v && (acc &&& nb v == 0)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨(hI v hv).2, Nat.eq_of_testBit_eq fun j => ?_⟩
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
        cases hj : acc.testBit j
        · exact Or.inl rfl
        · exact Or.inr (hind v j (by simp [Nat.testBit_or, hv]) (by simp [Nat.testBit_or, hj]))
      have h2 : forallIndep nb X p vs (acc ||| 2 ^ v) = true := by
        rcases h.2 with h2 | h2
        · rw [hcond] at h2; exact absurd h2 (by simp)
        · exact h2
      rw [← hsplit]
      refine ih _ _ h2 (fun i hi => ?_) (by rw [hsplit]; exact hind)
      simp only [Nat.testBit_xor, Nat.testBit_two_pow] at hi
      by_cases hiv : v = i
      · subst hiv; simp [hv] at hi
      · simp only [hiv, decide_false, Bool.xor_false] at hi
        obtain ⟨hmem, hX⟩ := hI i hi
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact absurd rfl hiv
        · exact ⟨hmem, hX⟩

theorem testBit_extendIndep {nb : ℕ → ℕ} {X I i : ℕ} (h : I.testBit i = true) :
    (extendIndep nb n X I).testBit i = true := by
  unfold extendIndep
  generalize List.range n = l
  induction l generalizing I with
  | nil => exact h
  | cons v l ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · simp [Nat.testBit_or, h]
    · exact h

theorem getD_range_map {f : ℕ → ℕ} {v : ℕ} (hv : v < n) :
    ((List.range n).map f).getD v 0 = f v := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem mem_wOf {tok : List ℕ} {v : Fin n} : v ∈ wOf tok ↔ tokOf tok v ≠ 0 := by
  simp [wOf]

theorem tokOf_restrictTok {tok : List ℕ} {X : ℕ} {v : Fin n} :
    tokOf (restrictTok n tok X) v = if X.testBit v then tokOf tok v else 0 := by
  simp only [tokOf, restrictTok, getD_range_map v.2]

theorem tokOf_nextTok {tok : List ℕ} {X J : ℕ} {v : Fin n} :
    tokOf (nextTok n tok X J) v =
      if J.testBit v then 0 else if X.testBit v then tokOf tok v - 1 else tokOf tok v := by
  simp only [tokOf, nextTok, getD_range_map v.2]

variable {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {nb : ℕ → ℕ}

/-- If every entry of a certificate passes the check, Painter loses from every certified
position. -/
theorem not_paintable_of_check (hnb : ∀ v w : Fin n, (nb v).testBit w = decide (H.Adj v w))
    (cert : List ListerEntry) (hcert : cert.all (checkEntry n nb (cert.map ListerEntry.tok)) = true) :
    ∀ tok ∈ cert.map ListerEntry.tok, ¬Paintable H (wOf tok) (tokOf tok) := by
  intro tok
  induction hs : tok.sum using Nat.strong_induction_on generalizing tok with
  | _ s ih =>
    intro htok hP
    subst hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 htok
    have hc := List.all_eq_true.1 hcert e he
    simp only [checkEntry, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hX0, hXlt⟩, hXW⟩, hrest⟩ := hc
    -- a certified successor position is a win for Lister
    have hsucc : ∀ t2 : List ℕ, (cert.map ListerEntry.tok).contains t2 = true →
        t2.sum < e.tok.sum → ¬Paintable H (wOf t2) (tokOf t2) := fun t2 hmem hlt =>
      ih _ hlt t2 rfl (by simpa using hmem)
    have hXsub : (ofMask e.X : Finset (Fin n)) ⊆ wOf e.tok := by
      intro v hv
      rw [mem_ofMask] at hv
      rw [mem_wOf, tokOf]
      rcases hXW v v.2 with h | h
      · rw [hv] at h; exact absurd h (by simp)
      · exact h
    cases hmark : e.mark with
    | false =>
      simp only [hmark, Bool.false_eq_true, ite_false, Bool.and_eq_true,
        decide_eq_true_eq] at hrest
      refine hsucc _ hrest.1 hrest.2 (hP.mono (fun v hv => ?_) (fun v hv => le_of_eq ?_))
      · rw [mem_wOf, tokOf_restrictTok] at hv
        rw [mem_wOf]
        split_ifs at hv
        · exact hv
        · exact absurd rfl hv
      · rw [mem_wOf, tokOf_restrictTok] at hv
        rw [tokOf_restrictTok]
        split_ifs at hv ⊢
        · rfl
        · exact absurd rfl hv
    | true =>
      simp only [hmark, ite_true] at hrest
      -- Lister marks `ofMask e.X`
      have hne : (ofMask e.X : Finset (Fin n)).Nonempty := by
        have : ∃ i, e.X.testBit i = true := by
          by_contra hno
          exact hX0 (Nat.eq_of_testBit_eq fun i => by
            simpa using fun h : e.X.testBit i = true => hno ⟨i, h⟩)
        obtain ⟨i, hi⟩ := this
        exact ⟨⟨i, lt_of_testBit hXlt hi⟩, by simpa using hi⟩
      obtain ⟨-, hmove⟩ := paintable_iff.1 hP
      obtain ⟨I, hIX, hIind, hPI⟩ := hmove _ hXsub hne
      obtain ⟨m, hm, rfl⟩ := exists_ofMask I
      have hpos := (paintable_iff.1 hPI).1
      have hpm := forallIndep_sound (List.range n) 0 m hrest (fun i hi => ?_) (fun i j hi hj => ?_)
      · rw [Nat.zero_or] at hpm
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at hpm
        rcases hpm with ⟨v, hv, ⟨hvX, hvm⟩, hv1⟩ | ⟨hmem, hlt⟩
        · -- a marked vertex outside `I` gives up its last token
          have hvW : (⟨v, hv⟩ : Fin n) ∈ wOf e.tok \ ofMask m := by
            refine mem_sdiff.2 ⟨hXsub (by simpa using hvX), by simpa using hvm⟩
          have := hpos _ hvW
          have hvX' : (⟨v, hv⟩ : Fin n) ∈ (ofMask e.X : Finset (Fin n)) := by simpa using hvX
          simp only [hvX', ↓reduceIte, tokOf] at this
          omega
        · refine hsucc _ hmem hlt (hPI.mono (fun v hv => ?_) (fun v hv => le_of_eq ?_))
          · rw [mem_wOf, tokOf_nextTok] at hv
            rw [mem_sdiff, mem_wOf, mem_ofMask]
            split_ifs at hv with hJ hXv
            · exact absurd rfl hv
            · refine ⟨by omega, fun hvm => ?_⟩
              rw [testBit_extendIndep hvm] at hJ; exact absurd hJ (by simp)
            · refine ⟨hv, fun hvm => ?_⟩
              rw [testBit_extendIndep hvm] at hJ; exact absurd hJ (by simp)
          · rw [mem_wOf, tokOf_nextTok] at hv
            rw [tokOf_nextTok]
            simp only [mem_ofMask]
            split_ifs at hv ⊢ <;> first | rfl | exact absurd rfl hv
      · -- the bits of `m` lie in `X`
        have hin : i < n := lt_of_testBit hm hi
        refine ⟨List.mem_range.2 hin, ?_⟩
        have := hIX (show (⟨i, hin⟩ : Fin n) ∈ ofMask m by simpa using hi)
        simpa using this
      · -- `m` is independent
        rw [Nat.zero_or] at hi hj
        have hin : i < n := lt_of_testBit hm hi
        have hjn : j < n := lt_of_testBit hm hj
        rw [hnb ⟨i, hin⟩ ⟨j, hjn⟩]
        by_cases hij : i = j
        · subst hij; simp
        · simp only [decide_eq_false_iff_not]
          exact hIind (by simpa using hi) (by simpa using hj) (fun h => hij (by simpa using h))

end OnlineListEdgeColouring
