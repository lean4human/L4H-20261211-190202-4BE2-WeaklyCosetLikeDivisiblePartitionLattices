import EvenPartitionRefines

@[irreducible] def zetaPartitions : Finset ZetaPartition := enumEven 4 Finset.univ

theorem zetaPartitions_iff (p : ZetaPartition) :
    p ∈ zetaPartitions ↔ IsEvenPartition Finset.univ p :=
  by
    have he := enumEven_iff 4 (Finset.univ : ZetaBlock) p (by simp)
    delta zetaPartitions
    exact he

def zetaStrict (p q : ZetaPartition) : Prop := zetaRefines p q ∧ p ≠ q

noncomputable def zetaCovers (q : ZetaPartition) : Finset ZetaPartition := by
  classical
  exact zetaPartitions.filter fun p =>
    zetaStrict p q ∧ ¬ ∃ r ∈ zetaPartitions, zetaStrict p r ∧ zetaStrict r q

theorem zetaCover_card (p q : ZetaPartition) (hp : p ∈ zetaPartitions) (hq : q ∈ zetaPartitions)
    (hr : zetaRefines p q) (hcard : p.card = q.card + 1) : p ∈ zetaCovers q := by
  classical
  have hne : p ≠ q := by
    rintro rfl
    omega
  unfold zetaCovers
  apply Finset.mem_filter.mpr
  refine ⟨hp, ⟨hr, hne⟩, ?_⟩
  rintro ⟨r, hr, hpr, hrq⟩
  have h₁ := zetaRefines_card_strict ((zetaPartitions_iff _).mp hp) ((zetaPartitions_iff _).mp hr) hpr.1 hpr.2
  have h₂ := zetaRefines_card_strict ((zetaPartitions_iff _).mp hr) ((zetaPartitions_iff _).mp hq) hrq.1 hrq.2
  omega

def splitEvenBlock (p : ZetaPartition) (b c : ZetaBlock) : ZetaPartition :=
  insert c (insert (b \ c) (p.erase b))

theorem even_split {q : ZetaPartition} (hq : q ∈ zetaPartitions)
    {b c : ZetaBlock} (hb : b ∈ q) (hc : c ⊆ b) (hcc : c.card = 2) (hbc : 4 ≤ b.card) :
    splitEvenBlock q b c ∈ zetaPartitions ∧
      zetaRefines (splitEvenBlock q b c) q ∧
      (splitEvenBlock q b c).card = q.card + 1 := by
  have hq' := (zetaPartitions_iff _).mp hq
  have hn : c.Nonempty := Finset.card_pos.mp (by omega)
  have hdsub : b \ c ⊆ (Finset.univ : ZetaBlock) \ c := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have hdcard := Finset.card_sdiff_of_subset hc
  have hd : (b \ c).Nonempty := Finset.card_pos.mp (by omega)
  have hddiv : 2 ∣ (b \ c).card := by
    have hbdiv := (hq'.1 b hb).2.2
    omega
  have hremove : ((Finset.univ : ZetaBlock) \ c) \ (b \ c) = Finset.univ \ b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto_set
  have ht := even_erase_block hq' hb
  rw [← hremove] at ht
  have ins1 := even_insert_block hd hdsub hddiv ht
  have ins2 := even_insert_block (s := Finset.univ) hn (Finset.subset_univ c) (by simp [hcc]) ins1
  refine ⟨(zetaPartitions_iff _).mpr ins2, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨b,hb,hc⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨b,hb,Finset.sdiff_subset⟩
    · exact ⟨x,Finset.mem_of_mem_erase hx,Finset.Subset.rfl⟩
  · have hnot {x : ZetaBlock} (hx : x ⊆ b) (hnx : x.Nonempty) : x ∉ q.erase b := by
      intro he
      obtain ⟨i,hi⟩ := hnx
      exact (Finset.ne_of_mem_erase he)
        (even_unique_block hq' (Finset.mem_of_mem_erase he) hb hi (hx hi))
    have hcd : c ≠ b \ c := by
      intro he
      obtain ⟨i,hi⟩ := hn
      exact (Finset.mem_sdiff.mp (he ▸ hi)).2 hi
    unfold splitEvenBlock
    rw [Finset.card_insert_of_notMem (by simpa [hcd] using hnot hc hn),
      Finset.card_insert_of_notMem (hnot Finset.sdiff_subset hd), Finset.card_erase_of_mem hb]
    have hp : 0 < q.card := Finset.card_pos.mpr ⟨b,hb⟩
    omega

noncomputable def zetaJoins : Finset ZetaPartition := by
  classical
  exact zetaPartitions.filter fun q => (zetaCovers q).card ≤ 1

theorem zeta_has_two_covers {q : ZetaPartition} (hq : q ∈ zetaPartitions)
    (hn : q.card < 4) : 2 ≤ (zetaCovers q).card := by
  have hpart := (zetaPartitions_iff _).mp hq
  have hlarge : ∃ b ∈ q, 4 ≤ b.card := by
    by_contra! h
    have hcard := even_card_eq_sum hpart
    have hc : (Finset.univ : ZetaBlock).card = 8 := by simp
    rw [hc] at hcard
    have hsmall : ∑ b ∈ q, b.card ≤ ∑ _ ∈ q, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro b hb
      have hd := (hpart.1 b hb).2.2
      have hlt := h b hb
      omega
    simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hsmall
    omega
  obtain ⟨b,hb,hl⟩ := hlarge
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ b.card by omega)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp htc
  let c : ZetaBlock := {x,y}
  let d : ZetaBlock := {x,z}
  have hcsub : c ⊆ b := Finset.Subset.trans (by simp [c]) ht
  have hdsub : d ⊆ b := Finset.Subset.trans (by simp [d]) ht
  obtain ⟨hc,hrc,hcc⟩ := even_split hq hb hcsub (by simp [c,hxy]) hl
  obtain ⟨hd,hrd,hdc⟩ := even_split hq hb hdsub (by simp [d,hxz]) hl
  have hm := zetaCover_card _ _ hc hq hrc hcc
  have hn := zetaCover_card _ _ hd hq hrd hdc
  have hh : splitEvenBlock q b c ≠ splitEvenBlock q b d := by
    intro he
    have hci : c ∈ splitEvenBlock q b c := Finset.mem_insert_self _ _
    have hdi : d ∈ splitEvenBlock q b c := he ▸ Finset.mem_insert_self _ _
    have heq := even_unique_block ((zetaPartitions_iff _).mp hc) hci hdi
      (show x ∈ c by simp [c]) (show x ∈ d by simp [d])
    have hy : y ∈ d := heq ▸ (show y ∈ c by simp [c])
    simp [d, hxy.symm, hyz] at hy
  have hsub : {splitEvenBlock q b c, splitEvenBlock q b d} ⊆ zetaCovers q := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hlast
    · exact hm
    · obtain rfl := Finset.mem_singleton.mp hlast
      exact hn
  simpa [hh] using Finset.card_le_card hsub

theorem zeta_join_iff (q : ZetaPartition) :
    q ∈ zetaJoins ↔ q ∈ zetaPartitions ∧ q.card = 4 := by
  classical
  unfold zetaJoins
  rw [Finset.mem_filter]
  refine and_congr_right fun hq => ?_
  have hle : q.card ≤ 4 := by
    have hc := even_card_le ((zetaPartitions_iff _).mp hq)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  constructor
  · intro h
    by_contra hne
    have hc := zeta_has_two_covers hq (by omega)
    omega
  · intro h
    have he : zetaCovers q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      unfold zetaCovers at hp
      obtain ⟨hpp,hpq,_⟩ := Finset.mem_filter.mp hp
      have hr := zetaRefines_card_strict ((zetaPartitions_iff _).mp hpp)
        ((zetaPartitions_iff _).mp hq) hpq.1 hpq.2
      have hb := even_card_le ((zetaPartitions_iff _).mp hpp)
      simp only [Finset.card_univ, Fintype.card_fin] at hb
      omega
    simp [he]
