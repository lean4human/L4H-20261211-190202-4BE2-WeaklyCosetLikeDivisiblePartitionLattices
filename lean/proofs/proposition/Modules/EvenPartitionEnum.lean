import Mathlib

abbrev ZetaBlock := Finset (Fin 8)
abbrev ZetaPartition := Finset ZetaBlock

def IsEvenPartition (s : ZetaBlock) (p : ZetaPartition) : Prop :=
  (∀ b ∈ p, b.Nonempty ∧ b ⊆ s ∧ 2 ∣ b.card) ∧
  ∀ i ∈ s, ∃! b : ZetaBlock, b ∈ p ∧ i ∈ b

def partitionBlocks (s : ZetaBlock) : Finset ZetaBlock :=
  s.powerset.filter fun b => b.Nonempty ∧ 2 ∣ b.card

def enumEven : ℕ → ZetaBlock → Finset ZetaPartition
  | 0, s => if s = ∅ then {∅} else ∅
  | n + 1, s =>
    if hs : s.Nonempty then
      ((partitionBlocks s).filter fun b => s.min' hs ∈ b).biUnion
        fun b => (enumEven n (s \ b)).image (insert b)
    else {∅}

theorem even_empty_iff (p : ZetaPartition) : IsEvenPartition ∅ p ↔ p = ∅ := by
  constructor
  · intro hp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hs := (hp.1 b hb).2.1
    rw [Finset.subset_empty] at hs
    exact (hp.1 b hb).1.ne_empty hs
  · rintro rfl
    simp [IsEvenPartition]

theorem even_erase_block {s : ZetaBlock} {p : ZetaPartition} (hp : IsEvenPartition s p)
    {b : ZetaBlock} (hb : b ∈ p) : IsEvenPartition (s \ b) (p.erase b) := by
  constructor
  · intro c hc
    obtain ⟨hne, hcp⟩ := Finset.mem_erase.mp hc
    refine ⟨(hp.1 c hcp).1, ?_, (hp.1 c hcp).2.2⟩
    intro x hx
    have hxs := (hp.1 c hcp).2.1 hx
    apply Finset.mem_sdiff.mpr
    refine ⟨hxs, fun hxb => hne ?_⟩
    obtain ⟨d, _, hd⟩ := hp.2 x hxs
    exact (hd c ⟨hcp,hx⟩).trans (hd b ⟨hb,hxb⟩).symm
  · intro x hxs
    obtain ⟨hxs,hxb⟩ := Finset.mem_sdiff.mp hxs
    obtain ⟨c, hc, hu⟩ := hp.2 x hxs
    have hne : c ≠ b := fun e => hxb (e ▸ hc.2)
    exact ⟨c, ⟨Finset.mem_erase.mpr ⟨hne,hc.1⟩,hc.2⟩,
      fun d hd => hu d ⟨Finset.mem_of_mem_erase hd.1,hd.2⟩⟩

theorem even_insert_block {s b : ZetaBlock} {p : ZetaPartition}
    (hb : b.Nonempty) (hbs : b ⊆ s) (heven : 2 ∣ b.card)
    (hp : IsEvenPartition (s \ b) p) : IsEvenPartition s (insert b p) := by
  constructor
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨hb,hbs,heven⟩
    · exact ⟨(hp.1 c hc).1, (hp.1 c hc).2.1.trans Finset.sdiff_subset, (hp.1 c hc).2.2⟩
  · intro x hxs
    by_cases hxb : x ∈ b
    · refine ⟨b, ⟨Finset.mem_insert_self _ _,hxb⟩, ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc.1 with rfl | hcp
      · rfl
      · exact False.elim ((Finset.mem_sdiff.mp ((hp.1 c hcp).2.1 hc.2)).2 hxb)
    · obtain ⟨c,hc,hu⟩ := hp.2 x (Finset.mem_sdiff.mpr ⟨hxs,hxb⟩)
      refine ⟨c,⟨Finset.mem_insert_of_mem hc.1,hc.2⟩,?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd.1 with rfl | hdp
      · exact False.elim (hxb hd.2)
      · exact hu _ ⟨hdp,hd.2⟩

theorem enumEven_iff (n : ℕ) (s : ZetaBlock) (p : ZetaPartition)
    (hs : s.card ≤ 2 * n) : p ∈ enumEven n s ↔ IsEvenPartition s p := by
  induction n generalizing s p with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hempty, enumEven, even_empty_iff]
  | succ n ih =>
    by_cases hn : s.Nonempty
    · rw [enumEven, dite_eq_left hn]
      constructor
      · intro h
        obtain ⟨b,hb,hp⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hb, _⟩ := Finset.mem_filter.mp hb
        obtain ⟨hsub,hb⟩ := Finset.mem_filter.mp hb
        have hsub := Finset.mem_powerset.mp hsub
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        have hbcard := Finset.Nonempty.card_pos hb.1
        have hsplit := Finset.card_sdiff_of_subset hsub
        exact even_insert_block hb.1 hsub hb.2 ((ih _ _ (by omega)).mp hq)
      · intro hp
        obtain ⟨b,⟨hbp,hr⟩,_⟩ := hp.2 _ (Finset.min'_mem _ hn)
        obtain ⟨hbn,hbs,hbd⟩ := hp.1 b hbp
        have hbcard := Finset.Nonempty.card_pos hbn
        have hsplit := Finset.card_sdiff_of_subset hbs
        apply Finset.mem_biUnion.mpr
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hbs,hbn,hbd⟩,hr⟩, Finset.mem_image.mpr ?_⟩
        exact ⟨p.erase b, (ih _ _ (by omega)).mpr (even_erase_block hp hbp),
          Finset.insert_erase hbp⟩
    · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [enumEven, hs0, even_empty_iff]
