module

public import Mathlib.Combinatorics.Nullstellensatz

/-!
# The Alon–Tarsi colouring lemma, with a computable coefficient

`edgePoly es` is the graph polynomial `∏ (X u - X v)` over a list `es` of vertex pairs.
`coeffRec es d` computes its coefficient at `x^d` by expanding one factor at a time
(`coeffRec_eq`). If that coefficient is not zero and the degrees add up, Alon's Combinatorial
Nullstellensatz (Mathlib's `combinatorial_nullstellensatz_exists_eval_nonzero`) gives, for any
lists `S v` with more than `d v` integers, a choice `x v ∈ S v` with `x u ≠ x v` for every pair
`(u, v)` of `es` (`exists_ne_of_coeffRec`).
-/

set_option autoImplicit false

@[expose] public section

namespace OnlineListEdgeColouring

open MvPolynomial Finsupp

variable {n : ℕ}

/-- The graph polynomial `∏ (X u - X v)` of a list of vertex pairs. -/
noncomputable def edgePoly (es : List (Fin n × Fin n)) : MvPolynomial (Fin n) ℤ :=
  (es.map fun e => X e.1 - X e.2).prod

/-- The coefficient of `x^d` in `edgePoly es`, computed one factor at a time. -/
def coeffRec : List (Fin n × Fin n) → (Fin n → ℕ) → ℤ
  | [], d => if ∀ i, d i = 0 then 1 else 0
  | e :: es, d =>
      (if d e.1 = 0 then 0 else coeffRec es (Function.update d e.1 (d e.1 - 1))) -
      (if d e.2 = 0 then 0 else coeffRec es (Function.update d e.2 (d e.2 - 1)))

theorem sub_single_eq {d : Fin n → ℕ} {i : Fin n} :
    equivFunOnFinite.symm d - single i 1 = equivFunOnFinite.symm (Function.update d i (d i - 1)) := by
  ext j
  simp only [coe_tsub, Pi.sub_apply, coe_equivFunOnFinite_symm, single_apply,
    Function.update_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem coeff_X_mul_edge {d : Fin n → ℕ} {i : Fin n} {p : MvPolynomial (Fin n) ℤ} :
    (X i * p).coeff (equivFunOnFinite.symm d) =
      if d i = 0 then 0 else p.coeff (equivFunOnFinite.symm (Function.update d i (d i - 1))) := by
  rw [coeff_X_mul']
  by_cases hi : d i = 0
  · simp [hi]
  · simp [hi, sub_single_eq]

theorem coeffRec_eq : ∀ (es : List (Fin n × Fin n)) (d : Fin n → ℕ),
    coeffRec es d = (edgePoly es).coeff (equivFunOnFinite.symm d)
  | [], d => by
    simp only [coeffRec, edgePoly, List.map_nil, List.prod_nil, coeff_one]
    have : (0 = equivFunOnFinite.symm d) ↔ ∀ i, d i = 0 := by
      constructor
      · intro h i
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h
        simpa using this.symm
      · intro h
        ext i
        simp [h i]
    by_cases h : ∀ i, d i = 0
    · simp [h, this.2 h]
    · have h' : ¬(0 = equivFunOnFinite.symm d) := fun h' => h (this.1 h')
      simp only [h, h', ↓reduceIte]
  | e :: es, d => by
    have h1 := coeffRec_eq es (Function.update d e.1 (d e.1 - 1))
    have h2 := coeffRec_eq es (Function.update d e.2 (d e.2 - 1))
    simp only [coeffRec, edgePoly, List.map_cons, List.prod_cons, sub_mul, coeff_sub,
      coeff_X_mul_edge] at h1 h2 ⊢
    rw [h1, h2]

theorem totalDegree_edgePoly_le : ∀ es : List (Fin n × Fin n),
    (edgePoly es).totalDegree ≤ es.length
  | [] => by simp [edgePoly]
  | e :: es => by
    have ih := totalDegree_edgePoly_le es
    simp only [edgePoly, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    calc ((X e.1 - X e.2) * (es.map fun e : Fin n × Fin n => (X e.1 - X e.2 : MvPolynomial (Fin n) ℤ)).prod).totalDegree
        ≤ (X e.1 - X e.2 : MvPolynomial (Fin n) ℤ).totalDegree +
          (es.map fun e : Fin n × Fin n => (X e.1 - X e.2 : MvPolynomial (Fin n) ℤ)).prod.totalDegree :=
          totalDegree_mul _ _
      _ ≤ 1 + es.length := by
          gcongr
          calc (X e.1 - X e.2 : MvPolynomial (Fin n) ℤ).totalDegree
              ≤ max (X e.1 : MvPolynomial (Fin n) ℤ).totalDegree
                  (X e.2 : MvPolynomial (Fin n) ℤ).totalDegree := totalDegree_sub _ _
            _ = 1 := by simp [totalDegree_X]
      _ = es.length + 1 := by omega

/-- The Alon–Tarsi colouring lemma: a nonzero coefficient `coeffRec es d` of full degree gives a
choice from lists `S v` of more than `d v` integers that separates every pair of `es`. -/
theorem exists_ne_of_coeffRec {es : List (Fin n × Fin n)} {d : Fin n → ℕ}
    (hc : coeffRec es d ≠ 0) (hsum : ∑ i, d i = es.length) (S : Fin n → Finset ℤ)
    (hS : ∀ i, d i < (S i).card) :
    ∃ x : Fin n → ℤ, (∀ i, x i ∈ S i) ∧ ∀ e ∈ es, x e.1 ≠ x e.2 := by
  rw [coeffRec_eq] at hc
  set t : Fin n →₀ ℕ := equivFunOnFinite.symm d with ht
  have htdeg : t.degree = es.length := by
    rw [degree_eq_sum, ← hsum]
    simp [t]
  have hdeg : (edgePoly es).totalDegree = t.degree := by
    apply le_antisymm
    · rw [htdeg]; exact totalDegree_edgePoly_le es
    · have := le_totalDegree (MvPolynomial.mem_support_iff.2 hc)
      simpa [degree_apply, Finsupp.sum] using this
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (edgePoly es) t hc hdeg
    S (fun i => by simpa [t] using hS i)
  refine ⟨x, hx, fun e he heq => hne ?_⟩
  rw [edgePoly, map_list_prod]
  apply List.prod_eq_zero
  rw [List.map_map]
  exact List.mem_map.2 ⟨e, he, by simp [heq]⟩

end OnlineListEdgeColouring
