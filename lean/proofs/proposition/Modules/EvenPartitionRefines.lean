import EvenPartitionEnum

def zetaRefines (p q : ZetaPartition) : Prop :=
  ∀ b ∈ p, ∃ c ∈ q, b ⊆ c

theorem even_unique_block {s : ZetaBlock} {p : ZetaPartition} (hp : IsEvenPartition s p)
    {b c : ZetaBlock} (hb : b ∈ p) (hc : c ∈ p) {i : Fin 8}
    (hi : i ∈ b) (hj : i ∈ c) : b = c := by
  obtain ⟨_,_,hu⟩ := hp.2 i ((hp.1 b hb).2.1 hi)
  exact (hu b ⟨hb,hi⟩).trans (hu c ⟨hc,hj⟩).symm

theorem even_card_eq_sum {s : ZetaBlock} {p : ZetaPartition} (hp : IsEvenPartition s p) :
    s.card = ∑ b ∈ p, b.card := by
  have hd : (p : Set ZetaBlock).PairwiseDisjoint id := by
    intro a ha b hb hne
    exact Finset.disjoint_left.mpr fun _ hxa hxb => hne (even_unique_block hp ha hb hxa hxb)
  have he : p.biUnion id = s := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨b,hb,hxb⟩
      exact (hp.1 b hb).2.1 hxb
    · intro hx
      obtain ⟨b,hb,_⟩ := hp.2 x hx
      exact ⟨b,hb.1,hb.2⟩
  rw [← he, Finset.card_biUnion hd]
  rfl

theorem even_card_le {s : ZetaBlock} {p : ZetaPartition} (hp : IsEvenPartition s p) :
    2 * p.card ≤ s.card := by
  rw [even_card_eq_sum hp]
  have h : (∑ _ ∈ p, (2 : ℕ)) = 2 * p.card := by simp [Nat.mul_comm]
  rw [← h]
  apply Finset.sum_le_sum
  intro b hb
  have hg := (hp.1 b hb).1.card_pos
  have hd := (hp.1 b hb).2.2
  omega

theorem zetaRefines_card_strict {s : ZetaBlock} {p q : ZetaPartition}
    (hp : IsEvenPartition s p) (hq : IsEvenPartition s q)
    (hr : zetaRefines p q) (hne : p ≠ q) : q.card < p.card := by
  classical
  choose f hf using hr
  let g : ZetaBlock → ZetaBlock := fun b => if h : b ∈ p then f b h else ∅
  have hg (b : ZetaBlock) (hb : b ∈ p) : g b ∈ q ∧ b ⊆ g b := by
    simpa [g, hb] using hf b hb
  have hs : Set.SurjOn g (p : Set ZetaBlock) (q : Set ZetaBlock) := by
    intro c hc
    obtain ⟨i, hi⟩ := (hq.1 c hc).1
    obtain ⟨b, hb, _⟩ := hp.2 i ((hq.1 c hc).2.1 hi)
    have he : g b = c := even_unique_block hq (hg b hb.1).1 hc ((hg b hb.1).2 hb.2) hi
    exact ⟨b,hb.1,he⟩
  by_contra! hle
  have hi : Set.InjOn g (p : Set ZetaBlock) :=
    Finset.injOn_of_surjOn_of_card_le g (fun b hb => (hg b hb).1) hs hle
  have hfix : ∀ b ∈ p, g b = b := by
    intro b hb
    apply Finset.Subset.antisymm _ (hg b hb).2
    intro i hgi
    obtain ⟨c,hc,_⟩ := hp.2 i ((hq.1 (g b) (hg b hb).1).2.1 hgi)
    have he : g c = g b := even_unique_block hq (hg c hc.1).1 (hg b hb).1 ((hg c hc.1).2 hc.2) hgi
    have eq := hi hc.1 hb he
    simpa only [eq] using hc.2
  apply hne
  ext b
  constructor
  · intro hb
    simpa only [hfix b hb] using (hg b hb).1
  · intro hb
    obtain ⟨c,hc,he⟩ := hs hb
    rw [hfix c hc] at he
    exact he ▸ hc
