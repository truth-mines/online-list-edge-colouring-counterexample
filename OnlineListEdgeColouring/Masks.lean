module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Bitwise

/-!
# Vertex sets as bit masks

`ofMask m` is the set of vertices `i : Fin n` whose bit is set in `m`. Every vertex set is
`ofMask m` for exactly one `m < 2 ^ n` (`exists_ofMask`), so a check over all `m < 2 ^ n` is a check
over all vertex sets.
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open Finset

/-- The vertices whose bits are set in `m`. -/
def ofMask {n : ℕ} (m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i

@[simp] theorem mem_ofMask {n m : ℕ} {i : Fin n} : i ∈ ofMask m ↔ m.testBit i = true := by
  simp [ofMask]

theorem testBit_eq_false_of_lt_two_pow {n m i : ℕ} (hm : m < 2 ^ n) (hi : n ≤ i) :
    m.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.two_pos hi))

theorem ofMask_injective {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : (ofMask a : Finset (Fin n)) = ofMask b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun s => (⟨i, hi⟩ : Fin n) ∈ s) h
    simp only [mem_ofMask, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  · rw [testBit_eq_false_of_lt_two_pow ha (by omega), testBit_eq_false_of_lt_two_pow hb (by omega)]

/-- Every vertex set is given by a mask below `2 ^ n`. -/
theorem exists_ofMask {n : ℕ} (s : Finset (Fin n)) : ∃ m < 2 ^ n, ofMask m = s := by
  let f : Fin (2 ^ n) → Finset (Fin n) := fun m => ofMask m
  have hinj : Function.Injective f := fun a b h => Fin.ext (ofMask_injective a.2 b.2 h)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  obtain ⟨m, hm⟩ := hbij.2 s
  exact ⟨m, m.2, hm⟩

/-- A bit set in a mask below `2 ^ n` has position below `n`. -/
theorem lt_of_testBit {n m i : ℕ} (hm : m < 2 ^ n) (h : m.testBit i = true) : i < n := by
  by_contra hi
  rw [testBit_eq_false_of_lt_two_pow hm (by omega)] at h
  exact Bool.false_ne_true h

/-- `check m` for every `m < k`, tested from `k - 1` down so that the kernel evaluates it as a
loop. -/
def allBelow (check : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => check k && allBelow check k

theorem of_allBelow {check : ℕ → Bool} {k : ℕ} (h : allBelow check k = true) :
    ∀ m < k, check m = true := by
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact ih h.2 m hm
    · exact h.1

end OnlineListEdgeColouring
