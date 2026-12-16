import Mathlib

def fourAnimal (S : Finset (ℕ × ℕ)) : Prop :=
  (0, 0) ∈ S ∧ ∀ p ∈ S, p = (0, 0) ∨
    ∃ q ∈ S, ∃ k : ℕ, k ≤ 3 ∧ p = (q.1 + k, q.2 + 1)

def leftHalf (p : ℕ × ℕ) : Prop := 2 * p.1 ≤ 3 * p.2

noncomputable def fourCount (side : (ℕ × ℕ) → Prop) (n : ℕ) : ℕ := by
  classical
  exact (((Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).powerset).filter
    (fun S => S.card = n + 1 ∧ fourAnimal S ∧ ∀ p ∈ S, side p)).card

def wishpool_target_prop : Prop :=
  (∀ S : Finset (ℕ × ℕ), fourAnimal S → ∀ p ∈ S, p.1 ≤ 3 * p.2) ∧
  ∀ n : ℕ, fourCount leftHalf n = fourCount (fun p => 3 * p.2 ≤ 2 * p.1) n
