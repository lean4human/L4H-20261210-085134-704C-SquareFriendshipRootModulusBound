import Mathlib

open scoped BigOperators Classical

/-- The hub is none. Each petal has vertices indexed by 0, 1 and 2. -/
abbrev jahariAlikhaniSquareVertex (n : ℕ) := Option (Fin n × Fin 3)

/-- In each petal the edges form the cycle hub, 0, 1, 2, hub. -/
def jahariAlikhaniSquareAdjacent {n : ℕ}
    (u v : jahariAlikhaniSquareVertex n) : Prop :=
  match u, v with
  | none, none => False
  | none, some (_, j) => j = 0 ∨ j = 2
  | some (_, j), none => j = 0 ∨ j = 2
  | some (i, j), some (k, l) =>
      i = k ∧ (j.val + 1 = l.val ∨ l.val + 1 = j.val)

/-- Evaluate the ordinary domination polynomial by summing over dominating subsets. -/
noncomputable def jahariAlikhaniSquareDominationEval (n : ℕ) (z : ℂ) : ℂ :=
  let subsets := (Finset.univ : Finset (jahariAlikhaniSquareVertex n)).powerset
  ∑ S ∈ subsets.filter (fun S =>
    ∀ v : jahariAlikhaniSquareVertex n,
      v ∈ S ∨ ∃ u ∈ S, jahariAlikhaniSquareAdjacent u v), z ^ S.card

/-- Jahari and Alikhani, arXiv:1501.05856v1, Question 2, p. 6. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0 < t → ∀ z : ℂ,
    jahariAlikhaniSquareDominationEval n z = 0 →
      ‖z‖ ≤ max 8 (max (1 + Real.exp t) ((3 + Real.sqrt (21 + 8 * (n : ℝ) / t)) / 2))
