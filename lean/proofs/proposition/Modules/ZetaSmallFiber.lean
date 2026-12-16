import ZetaPairCounts

noncomputable def zetaBelow (q : ZetaPartition) : Finset ZetaPartition := by
  classical
  exact zetaJoins.filter fun p => zetaRefines p q

theorem zeta_two_small_blocks {q : ZetaPartition} (hq : IsEvenPartition Finset.univ q)
    (hcard : 3 ≤ q.card) : ∃ b ∈ q, ∃ c ∈ q, b ≠ c ∧ b.card = 2 ∧ c.card = 2 := by
  have h2 (b : ZetaBlock) (hb : b ∈ q) : 2 ≤ b.card := by
    have hn := (hq.1 b hb).1.card_pos
    have hd := (hq.1 b hb).2.2
    omega
  have htotal := even_card_eq_sum hq
  simp only [Finset.card_univ, Fintype.card_fin] at htotal
  have hsmall : (q.filter fun b => ¬ b.card = 2).card ≤ 1 := by
    by_contra! hn
    obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp hn
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
    have hcb : c ∈ q.erase b := Finset.mem_erase.mpr ⟨hbc.symm,hc⟩
    have hb4 : 4 ≤ b.card := by have := (hq.1 b hb).2.2; have := h2 b hb; omega
    have hc4 : 4 ≤ c.card := by have := (hq.1 c hc).2.2; have := h2 c hc; omega
    have hr : ∑ _ ∈ (q.erase b).erase c, (2 : ℕ) ≤ ∑ a ∈ (q.erase b).erase c, a.card := by
      exact Finset.sum_le_sum fun a ha => h2 a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem hcb] at hr
    have h₁ := Finset.sum_erase_add (s := q) (f := fun b => b.card) hb
    have h₂ := Finset.sum_erase_add (s := q.erase b) (f := fun b => b.card) hcb
    omega
  have hc := Finset.card_filter_add_card_filter_not (s := q) (p := fun b => b.card = 2)
  obtain ⟨b,hb,c,hc,hne⟩ := Finset.one_lt_card.mp
    (show 1 < (q.filter fun b => b.card = 2).card by omega)
  exact ⟨b,(Finset.mem_filter.mp hb).1,c,(Finset.mem_filter.mp hc).1,hne,
    (Finset.mem_filter.mp hb).2,(Finset.mem_filter.mp hc).2⟩

theorem zeta_pair_forced {p q : ZetaPartition} (hp : IsEvenPartition Finset.univ p)
    (ha : ∀ b ∈ p, b.card = 2) (hq : IsEvenPartition Finset.univ q) (hr : zetaRefines p q)
    {b : ZetaBlock} (hb : b ∈ q) (hb2 : b.card = 2) : b ∈ p := by
  obtain ⟨x, hx⟩ := (hq.1 b hb).1
  obtain ⟨c, hc, _⟩ := hp.2 x (Finset.mem_univ x)
  obtain ⟨e,he,hce⟩ := hr c hc.1
  have eq : e = b := even_unique_block hq he hb (hce hc.2) hx
  have hcb : c ⊆ b := eq ▸ hce
  have hc2 := ha c hc.1
  have eq' := Finset.eq_of_subset_of_card_le hcb (by omega)
  exact eq' ▸ hc.1

theorem even_same_four {p q shared : ZetaPartition}
    (hp : IsEvenPartition Finset.univ p) (hq : IsEvenPartition Finset.univ q)
    (hps : shared ⊆ p) (hqs : shared ⊆ q) (hc : shared.card = 3)
    (hpc : p.card = 4) (hqc : q.card = 4) : p = q := by
  have hcardp : (p \ shared).card = 1 := by
    rw [Finset.card_sdiff_of_subset hps, hpc,hc]
  have hcardq : (q \ shared).card = 1 := by
    rw [Finset.card_sdiff_of_subset hqs, hqc,hc]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcardp
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcardq
  have hap : a ∈ p \ shared := by simp [ha]
  have hbq : b ∈ q \ shared := by simp [hb]
  have hcontain {u v : ZetaPartition} {x y : ZetaBlock}
      (hu : IsEvenPartition Finset.univ u) (hv : IsEvenPartition Finset.univ v)
      (hshared : shared ⊆ u) (hx : x ∈ u \ shared) (hy : v \ shared = {y}) :
      x ⊆ y := by
    intro i hi
    obtain ⟨c,hc,_⟩ := hv.2 i (Finset.mem_univ i)
    have hn : c ∉ shared := by
      intro he
      have eq := even_unique_block hu (hshared he) (Finset.mem_sdiff.mp hx).1 hc.2 hi
      exact (Finset.mem_sdiff.mp hx).2 (eq ▸ he)
    have hcy : c ∈ v \ shared := Finset.mem_sdiff.mpr ⟨hc.1, hn⟩
    rw [hy] at hcy
    exact (Finset.mem_singleton.mp hcy) ▸ hc.2
  have he : a = b := Finset.Subset.antisymm (hcontain hp hq hps hap hb)
    (hcontain hq hp hqs hbq ha)
  have hep : (p \ shared) ∪ shared = p := Finset.sdiff_union_of_subset hps
  have heq : (q \ shared) ∪ shared = q := Finset.sdiff_union_of_subset hqs
  rw [ha,he] at hep
  rw [hb] at heq
  exact hep.symm.trans heq

theorem zeta_below_spec (p q : ZetaPartition) :
    p ∈ zetaBelow q ↔ IsEvenPartition Finset.univ p ∧ p.card = 4 ∧ zetaRefines p q := by
  classical
  unfold zetaBelow
  rw [Finset.mem_filter, zeta_join_iff, zetaPartitions_iff]
  exact and_assoc

theorem zeta_small_below {q : ZetaPartition} (hq : IsEvenPartition Finset.univ q) (hc : 3 ≤ q.card) :
    (zetaBelow q).card ≤ 3 := by
  classical
  obtain ⟨b,hb,c,hc,hne,hb2,hc2⟩ := zeta_two_small_blocks hq hc
  have hdis : Disjoint b c := Finset.disjoint_left.mpr
    fun _ hxb hxc => hne (even_unique_block hq hb hc hxb hxc)
  let left : ZetaBlock := Finset.univ \ (b ∪ c)
  have hsize : left.card = 4 := by
    dsimp [left]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_union_of_disjoint hdis, hb2, hc2]
  have hl : left.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hl
  have hout := (Finset.mem_sdiff.mp hi).2
  have htarget : (left.erase i).card = 3 := by rw [Finset.card_erase_of_mem hi,hsize]
  have hf (p : ZetaPartition) (hp : p ∈ zetaBelow q) :
      ∃ j ∈ left.erase i, ({i,j} : ZetaBlock) ∈ p := by
    obtain ⟨he,hcard,hr⟩ := (zeta_below_spec _ _).mp hp
    have hpair := (even_all_pair_iff he).mp hcard
    have hbp := zeta_pair_forced he hpair hq hr hb hb2
    have hcp := zeta_pair_forced he hpair hq hr hc hc2
    obtain ⟨a,ha,_⟩ := he.2 i (Finset.mem_univ i)
    have ha2 := hpair a ha.1
    have ha1 : (a.erase i).card = 1 := by rw [Finset.card_erase_of_mem ha.2, ha2]
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp ha1
    have heq : a = {i,j} := by rw [← Finset.insert_erase ha.2, hj]
    have hja : j ∈ a.erase i := by simp [hj]
    have hjl : j ∈ left := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro hh
      rcases Finset.mem_union.mp hh with hh | hh
      · have e := even_unique_block he ha.1 hbp (Finset.mem_of_mem_erase hja) hh
        exact hout (Finset.mem_union_left _ (e ▸ ha.2))
      · have e := even_unique_block he ha.1 hcp (Finset.mem_of_mem_erase hja) hh
        exact hout (Finset.mem_union_right _ (e ▸ ha.2))
    exact ⟨j, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hja,hjl⟩, heq ▸ ha.1⟩
  choose f hf using hf
  let g (p : ZetaPartition) : Fin 8 := if h : p ∈ zetaBelow q then f p h else i
  have hg (p : ZetaPartition) (hp : p ∈ zetaBelow q) :
      g p ∈ left.erase i ∧ ({i,g p} : ZetaBlock) ∈ p := by
    simpa [g,hp] using hf p hp
  have hginj : Set.InjOn g (zetaBelow q : Set ZetaPartition) := by
    intro p hp t ht he
    obtain ⟨hp',hp4,hpr⟩ := (zeta_below_spec _ _).mp hp
    obtain ⟨ht',ht4,htr⟩ := (zeta_below_spec _ _).mp ht
    have p2 := (even_all_pair_iff hp').mp hp4
    have t2 := (even_all_pair_iff ht').mp ht4
    have hbP := zeta_pair_forced hp' p2 hq hpr hb hb2
    have hcP := zeta_pair_forced hp' p2 hq hpr hc hc2
    have hbT := zeta_pair_forced ht' t2 hq htr hb hb2
    have hcT := zeta_pair_forced ht' t2 hq htr hc hc2
    let a : ZetaBlock := {i,g p}
    have haP : a ∈ p := (hg p hp).2
    have haT : a ∈ t := by simpa [a,he] using (hg t ht).2
    have hab : a ≠ b := fun e => hout (Finset.mem_union_left _ (e ▸ (Finset.mem_insert_self _ _)))
    have hac : a ≠ c := fun e => hout (Finset.mem_union_right _ (e ▸ (Finset.mem_insert_self _ _)))
    have hsP : {a,b,c} ⊆ p := by
      intro x hx
      have he : x = a ∨ x = b ∨ x = c := by simpa using hx
      rcases he with rfl | rfl | rfl
      · exact haP
      · exact hbP
      · exact hcP
    have hsT : {a,b,c} ⊆ t := by
      intro x hx
      have he : x = a ∨ x = b ∨ x = c := by simpa using hx
      rcases he with rfl | rfl | rfl
      · exact haT
      · exact hbT
      · exact hcT
    exact even_same_four hp' ht' hsP hsT (Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hne,rfl⟩) hp4 ht4
  have hh := Finset.card_le_card_of_injOn g (fun p hp => (hg p hp).1) hginj
  exact hh.trans_eq htarget
