import Mathlib

open scoped BigOperators Topology

def wishpool_target_prop : Prop :=
  ∀ a : ℕ → ℕ,
    a 0 = 1 →
    (∀ n : ℕ, 0 < n →
      a n = ∑ k ∈ Finset.range (n / 2 + 1),
        Nat.choose (n - k) k * 2 ^ (n - 2 * k) * a k) →
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (𝓝 (3 : ℝ))
