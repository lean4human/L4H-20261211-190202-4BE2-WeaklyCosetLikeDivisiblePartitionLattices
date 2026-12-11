import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ d n : ℕ, 0 < d → 0 < n →
      let points : Finset (Fin (d * n)) := Finset.univ
      let blocks := points.powerset.erase ∅
      let partitions := blocks.powerset.filter fun p =>
        (∀ b ∈ p, d ∣ b.card) ∧
          (∀ i : Fin (d * n), ∃! b : Finset (Fin (d * n)), b ∈ p ∧ i ∈ b)
      let refines := fun (p q : Finset (Finset (Fin (d * n)))) =>
        ∀ b ∈ p, ∃ c ∈ q, b ⊆ c
      let strictlyRefines := fun p q => refines p q ∧ p ≠ q
      let realLowerCovers := fun q =>
        partitions.filter fun p =>
          strictlyRefines p q ∧
            ¬ (∃ r ∈ partitions, strictlyRefines p r ∧ strictlyRefines r q)
      let joinIrreducibles := partitions.filter fun p => (realLowerCovers p).card ≤ 1
      let index := fun p =>
        (joinIrreducibles.card : ℂ) /
          ((joinIrreducibles.filter fun j => refines j p).card : ℂ)
      let muToTop := fun p : Finset (Finset (Fin (d * n))) =>
        (-1 : ℂ) ^ (p.card - 1) * (Nat.factorial (p.card - 1) : ℂ)
      ∃ (N : ℕ) (coeff : ℕ → ℂ), 1 ≤ N ∧ ∀ s : ℂ,
        partitions.sum (fun p => muToTop p * (index p) ^ (-s)) =
          (Finset.Icc 1 N).sum (fun m => coeff m * (m : ℂ) ^ (-s))
