import Mathlib

/-- Right endpoint after processing each one-based vertex, with a dummy entry at zero. -/
def kokTwoFiveCEndpoints : ℕ → Array ℕ
  | 0 => ([0] : List ℕ).toArray
  | i + 1 =>
    let endpoints := kokTwoFiveCEndpoints i
    let earlierNeighbors := ((Finset.range (i + 1)).filter
      fun k => 1 ≤ k ∧ i + 1 ≤ endpoints[k]!).card
    endpoints.push (2 * (i + 1) - earlierNeighbors)

abbrev KokTwoFiveCVertex (n : ℕ) := ↑(Finset.Icc 1 n)

/-- The underlying simple graph, truncated to the first `n` vertices. -/
def kokTwoFiveCJaco (n : ℕ) : SimpleGraph (KokTwoFiveCVertex n) where
  Adj u v := (u.val < v.val ∧ v.val ≤ (kokTwoFiveCEndpoints u.val).back!) ∨
    (v.val < u.val ∧ u.val ≤ (kokTwoFiveCEndpoints v.val).back!)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u h
    rcases h with h | h <;> exact (lt_irrefl u.val) h.1⟩

/-- The set of labels of the vertices attaining the maximum degree. -/
noncomputable def kokTwoFiveCDeltaSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun v : KokTwoFiveCVertex n =>
    (kokTwoFiveCJaco n).degree v = (kokTwoFiveCJaco n).maxDegree).map
      (Function.Embedding.subtype _)

/-- Kok's A134859 formula with the floor taken in the integers. -/
noncomputable def kokTwoFiveCOrder (t : ℕ) : ℤ :=
  2 * ⌊(t : ℝ) * ((1 + Real.sqrt 5) ^ 2 / 4)⌋ - ((t : ℤ) + 2)

/-- Johan Kok, arXiv:2507.16500v1, Conjecture 2.5(c). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((kokTwoFiveCDeltaSet n).card = 3 ↔
      ∃ t : ℕ, 2 ≤ t ∧ (n : ℤ) = kokTwoFiveCOrder t)
