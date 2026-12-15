import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ e : Fin (n + 1) ≃ Fin (n + 1),
      ∀ k : Fin (n + 1),
        Nat.Prime (4 * ((e k : ℕ) ^ 2 + (e (finRotate (n + 1) k) : ℕ)) + 1)
