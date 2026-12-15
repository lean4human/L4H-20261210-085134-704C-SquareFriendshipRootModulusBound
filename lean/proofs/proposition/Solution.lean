-- trureturing-ref: 0269ca813b7fd53f6e82ccd98d7b80c1073f688e
import Target
import D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

open D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

private theorem SquareFriendshipBridge.adj {n : ℕ} (u v : jahariAlikhaniSquareVertex n) :
    jahariAlikhaniSquareAdjacent u v ↔ (squareFriendship n).Adj v u := by
  rcases u with (_ | ⟨i, a⟩) <;> rcases v with (_ | ⟨j, b⟩)
  · rfl
  · change (b = 0 ∨ b = 2) ↔ b ≠ 1
    fin_cases b <;> decide
  · change (a = 0 ∨ a = 2) ↔ a ≠ 1
    fin_cases a <;> decide
  · change (i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ↔
      (j = i ∧ ((b = 1 ∧ a ≠ 1) ∨ (a = 1 ∧ b ≠ 1)))
    rw [eq_comm (a := j) (b := i)]
    have h : (a.val + 1 = b.val ∨ b.val + 1 = a.val) ↔
        ((b = 1 ∧ a ≠ 1) ∨ (a = 1 ∧ b ≠ 1)) := by
      fin_cases a <;> fin_cases b <;> decide
    rw [h]

private theorem SquareFriendshipBridge.dominates {n : ℕ}
    (S : Finset (jahariAlikhaniSquareVertex n)) :
    (∀ v : jahariAlikhaniSquareVertex n, v ∈ S ∨
      ∃ u ∈ S, jahariAlikhaniSquareAdjacent u v) ↔ Dominates (squareFriendship n) S := by
  constructor
  · intro h v
    rcases h v with hv | ⟨u, hu, huv⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr ((SquareFriendshipBridge.adj u v).mp huv)⟩
  · intro h v
    obtain ⟨u, hu, he | huv⟩ := h v
    · exact Or.inl (he ▸ hu)
    · exact Or.inr ⟨u, hu, (SquareFriendshipBridge.adj u v).mpr huv⟩

private theorem SquareFriendshipBridge.eval (n : ℕ) (z : ℂ) :
    (dominationPolynomial (squareFriendship n)).eval z =
      jahariAlikhaniSquareDominationEval n z := by
  classical
  have hs : dominatingSets (squareFriendship n) =
      (Finset.univ : Finset (jahariAlikhaniSquareVertex n)).powerset.filter
        (fun S => ∀ v : jahariAlikhaniSquareVertex n, v ∈ S ∨
          ∃ u ∈ S, jahariAlikhaniSquareAdjacent u v) := by
    ext S
    simp [dominatingSets, SquareFriendshipBridge.dominates]
  simp [dominationPolynomial, hs, jahariAlikhaniSquareDominationEval, Polynomial.eval_finsetSum]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ t ht z hz
  have h := complex_root_modulus_bound n z ((SquareFriendshipBridge.eval n z).trans hz) t ht
  exact h.trans (max_le_max (by norm_num) le_rfl)
