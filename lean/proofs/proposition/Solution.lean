-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Analytic.Asymptotics.HannaA092687

open Finset
open scoped BigOperators

open D5.S3.Analytic.Asymptotics.HannaA092687 (sequence)

/-- Every index in the sum satisfies the guard in the upstream recurrence. -/
private theorem fixedSequenceRecurrence {n : ℕ} (hn : 0 < n) :
    sequence n = ∑ k ∈ range (n / 2 + 1),
      Nat.choose (n - k) k * 2 ^ (n - 2 * k) * sequence k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  conv_lhs =>
    simp only [D5.S3.Analytic.Asymptotics.HannaA092687.sequence]
  apply sum_congr rfl
  intro k hk
  have hguard : k ≤ (m + 1) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp [hguard]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro a hzero hrec
  have hagree (n : ℕ) : a n = sequence n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simpa only [hn, D5.S3.Analytic.Asymptotics.HannaA092687.sequence] using hzero
      · have hp : 0 < n := by omega
        rw [hrec n hp, fixedSequenceRecurrence hp]
        apply sum_congr rfl
        intro k hk
        have hkr := mem_range.mp hk
        rw [ih k (by omega)]
  have hfun : a = sequence := funext hagree
  rw [hfun]
  exact D5.S3.Analytic.Asymptotics.HannaA092687.result
