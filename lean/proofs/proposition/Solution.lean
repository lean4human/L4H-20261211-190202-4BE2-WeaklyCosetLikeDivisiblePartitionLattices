import Target
import ZetaCounterexample

private noncomputable def zetaFrozenPartitions : Finset ZetaPartition := by
  classical
  exact ((Finset.univ : Finset (Fin (2 * 4))).powerset.erase ∅).powerset.filter fun p =>
    (∀ b ∈ p, 2 ∣ b.card) ∧
    (∀ i : Fin (2 * 4), ∃! b : Finset (Fin (2 * 4)), b ∈ p ∧ i ∈ b)

private theorem zeta_frozen_set : zetaFrozenPartitions = zetaPartitions := by
  classical
  ext p
  rw [zetaFrozenPartitions, zetaPartitions_iff, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub,heven,hcover⟩
    constructor
    · intro b hb
      have h := Finset.mem_erase.mp (hsub hb)
      exact ⟨Finset.nonempty_iff_ne_empty.mpr h.1,Finset.mem_powerset.mp h.2,heven b hb⟩
    · exact fun i _ => hcover i
  · rintro ⟨hblock,hcover⟩
    refine ⟨?_,fun b hb => (hblock b hb).2.2,fun i => hcover i (Finset.mem_univ _)⟩
    intro b hb
    exact Finset.mem_erase.mpr ⟨(hblock b hb).1.ne_empty,Finset.mem_powerset.mpr (hblock b hb).2.1⟩

private def zetaFrozenExpansion (partitions : Finset ZetaPartition)
    (N : ℕ) (coeff : ℕ → ℂ) : Prop := by
  classical
  let refines := fun (p q : ZetaPartition) =>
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
  let muToTop := fun p : ZetaPartition =>
    (-1 : ℂ) ^ (p.card - 1) * (Nat.factorial (p.card - 1) : ℂ)
  exact ∀ s : ℂ,
    partitions.sum (fun p => muToTop p * (index p) ^ (-s)) =
      (Finset.Icc 1 N).sum (fun m => coeff m * (m : ℂ) ^ (-s))

private theorem zeta_frozen_eval
    (P : Finset ZetaPartition) (hP : P = zetaPartitions) (N : ℕ) (c : ℕ → ℂ)
    (h : zetaFrozenExpansion P N c) : False := by
  classical
  subst P
  apply zeta_no_expansion N c
  intro s
  let refines (p q : ZetaPartition) := ∀ b ∈ p, ∃ c ∈ q, b ⊆ c
  let strictlyRefines (p q : ZetaPartition) := refines p q ∧ p ≠ q
  let realLowerCovers (q : ZetaPartition) :=
    zetaPartitions.filter fun p =>
      strictlyRefines p q ∧
        ¬ (∃ r ∈ zetaPartitions, strictlyRefines p r ∧ strictlyRefines r q)
  let joinIrreducibles := zetaPartitions.filter fun p => (realLowerCovers p).card ≤ 1
  let index (p : ZetaPartition) :=
    (joinIrreducibles.card : ℂ) /
      ((joinIrreducibles.filter fun j => refines j p).card : ℂ)
  have hs : (∑ p ∈ zetaPartitions, zetaWeight p * index p ^ (-s)) =
        ∑ m ∈ Finset.Icc 1 N, c m * (m : ℂ) ^ (-s) := by
    exact h s
  have hcover (q : ZetaPartition) : realLowerCovers q = zetaCovers q := by
    unfold realLowerCovers zetaCovers
    apply Finset.filter_congr
    intro p _
    rfl
  have hjoins : joinIrreducibles = zetaJoins := by
    unfold joinIrreducibles zetaJoins
    apply Finset.filter_congr
    intro p _
    rw [hcover]
  have hindex (p : ZetaPartition) : index p = zetaIndex p := by
    unfold index zetaIndex zetaBelow
    rw [hjoins]
    congr 2
    exact congrArg Finset.card (Finset.filter_congr fun j _ => Iff.rfl)
  simpa only [hindex] using hs

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  obtain ⟨N,coeff,_,he⟩ := h 2 4 (by decide) (by decide)
  have hraw : zetaFrozenExpansion zetaFrozenPartitions N coeff := by
    unfold zetaFrozenExpansion zetaFrozenPartitions
    dsimp only
    intro s
    exact he s
  exact zeta_frozen_eval _ zeta_frozen_set N coeff hraw
