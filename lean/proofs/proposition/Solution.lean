-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoTripleMaximizers

open D5.S0.Certificates
open D5.S3.ConceptDynamics.GraphColoring

private theorem kokEndpoints_eq (n : ℕ) :
    kokTwoFiveCEndpoints n = JacoExponentialDominationRefutation.endpointTable n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [kokTwoFiveCEndpoints, JacoExponentialDominationRefutation.endpointTable,
      JacoExponentialDominationRefutation.extendEndpoints, ih]

private theorem kokGraph_eq (n : ℕ) :
    kokTwoFiveCJaco n = JacoDomPathDiameterRefutation.jaco n := by
  ext u v
  simp only [kokTwoFiveCJaco, JacoDomPathDiameterRefutation.jaco,
    JacoExponentialDominationRefutation.Adj, JacoExponentialDominationRefutation.jacoRight,
    kokEndpoints_eq]

private theorem kokMaxPredicate_congr {V : Type} [Fintype V]
    {G H : SimpleGraph V} [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj]
    (h : G = H) (v : V) : (G.degree v = G.maxDegree) ↔ (H.degree v = H.maxDegree) := by
  subst H
  have hd : dG = dH := Subsingleton.elim _ _
  cases hd
  rfl

private theorem kokDeltaSet_eq (n : ℕ) :
    kokTwoFiveCDeltaSet n = JacoMaximumSet.jaconian n := by
  classical
  unfold kokTwoFiveCDeltaSet JacoMaximumSet.jaconian
  congr 1
  apply Finset.filter_congr
  intro v _
  exact @kokMaxPredicate_congr _ _ _ _ _ _ (kokGraph_eq n) v

private theorem kokOrder_succ (j : ℕ) :
    kokTwoFiveCOrder (j + 1) = (JacoTripleMaximizers.orders j : ℤ) := by
  have hphi : Real.goldenRatio ^ 2 = 2 + Real.goldenRatio⁻¹ := by
    rw [Real.goldenRatio_sq, Real.inv_goldenRatio]
    linarith [Real.goldenRatio_add_goldenConj]
  have harg :
      ((j + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 5) ^ 2 / 4) =
        ((2 * (j + 1) : ℕ) : ℝ) + ((j : ℝ) + 1) / Real.goldenRatio := by
    have hs : (1 + Real.sqrt 5) ^ 2 / 4 = Real.goldenRatio ^ 2 := by
      unfold Real.goldenRatio
      ring
    rw [hs, hphi, div_eq_mul_inv]
    push_cast
    ring
  have hfloor : (JacoEndpointBeatty.beattyOut j : ℤ) =
      ⌊((j : ℝ) + 1) / Real.goldenRatio⌋ := by
    unfold JacoEndpointBeatty.beattyOut
    exact Int.natCast_floor_eq_floor (by positivity)
  rw [kokTwoFiveCOrder, harg, Int.floor_natCast_add, ← hfloor,
    JacoTripleMaximizers.result.1]
  push_cast
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  rw [kokDeltaSet_eq]
  constructor
  · intro h
    obtain ⟨j, hj, horder⟩ := (JacoTripleMaximizers.result.2.2.1 n).mp h
    exact ⟨j + 1, by omega, by rw [kokOrder_succ, horder]⟩
  · rintro ⟨t, ht, horder⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = j + 1 := ⟨t - 1, by omega⟩
    rw [kokOrder_succ] at horder
    exact (JacoTripleMaximizers.result.2.2.1 n).mpr ⟨j, by omega, by omega⟩
