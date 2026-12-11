-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Analytic.Asymptotics.HannaA092687

open Filter Finset
open scoped BigOperators Topology

open D5.S3.Analytic.Asymptotics.HannaA092687 (sequence result)

/-- Remove the upstream definition's termination guard over its stated summation range. -/
private theorem fixedSequenceRecurrence {n : ℕ} (hn : 0 < n) :
    sequence n = ∑ k ∈ range (n / 2 + 1),
      Nat.choose (n - k) k * 2 ^ (n - 2 * k) * sequence k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [sequence]
  exact sum_congr rfl fun k hk => by
    simp [show k ≤ (m + 1) / 2 by simpa using mem_range.mp hk]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro a hzero hrec
  have hagree (n : ℕ) : a n = sequence n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simpa [hn, sequence] using hzero
      · have hp : 0 < n := by omega
        rw [hrec n hp, fixedSequenceRecurrence hp]
        apply sum_congr rfl
        intro k hk
        have hkr := mem_range.mp hk
        rw [ih k (by omega)]
  have hfun : a = sequence := funext hagree
  rw [hfun]
  exact result
