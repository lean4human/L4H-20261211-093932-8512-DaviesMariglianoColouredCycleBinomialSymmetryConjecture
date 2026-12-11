import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    let next : Fin n → Fin n := fun i =>
      ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    ∀ (color : Fin n → Fin n),
      let A : (Fin n → ℂ) → ℂ → Matrix (Fin n) (Fin n) ℂ :=
        fun weights diagonal i j =>
          if i = j then diagonal
          else if j = next i then weights (color i)
          else if i = next j then weights (color j)
          else 0
      let samePair : Fin n → Fin n → Fin n → Fin n → Prop :=
        fun i j k l => (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      ∀ (i j k l : Fin n), ¬ samePair i j k l →
        ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 →
          (∀ (weights : Fin n → ℂ) (diagonal : ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
            A weights diagonal * X = 1 → X * A weights diagonal = 1 →
              a * X i j = b * X k l) →
          a = b ∧
            ∃ σ : Equiv.Perm (Fin n),
              (∀ (weights : Fin n → ℂ) (diagonal : ℂ) (u v : Fin n),
                A weights diagonal (σ u) (σ v) = A weights diagonal u v) ∧
              samePair (σ i) (σ j) k l
