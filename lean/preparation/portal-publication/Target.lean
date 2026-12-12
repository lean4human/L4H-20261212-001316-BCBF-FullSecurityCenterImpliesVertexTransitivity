import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    let closerCount : Fin n → Fin n → ℕ := fun u v =>
      Nat.card {x : Fin n // G.dist x u < G.dist x v}
    let margin : Fin n → Fin n → ℤ := fun u v =>
      Int.ofNat (closerCount u v) - Int.ofNat (closerCount v u)
    let hasSecurityNumber : Fin n → ℤ → Prop := fun u value =>
      (∀ w, w ≠ u → value ≤ margin u w) ∧
        ∃ w, w ≠ u ∧ margin u w = value
    (∀ u v, u ≠ v → ∃ value, hasSecurityNumber u value ∧ hasSecurityNumber v value) →
      ∀ u v, ∃ σ : SimpleGraph.Iso G G, σ u = v
