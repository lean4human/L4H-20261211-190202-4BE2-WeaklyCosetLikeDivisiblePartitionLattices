import EvenPartitionCovers

def enumPairs : ℕ → ZetaBlock → Finset ZetaPartition
  | 0, s => if s = ∅ then {∅} else ∅
  | n + 1, s =>
    if hs : s.Nonempty then
      let i := s.min' hs
      (s.erase i).biUnion fun j =>
        (enumPairs n (s \ {i,j})).image (insert {i,j})
    else {∅}

theorem enumPairs_iff (n : ℕ) (s : ZetaBlock) (p : ZetaPartition)
    (hs : s.card ≤ 2 * n) :
    p ∈ enumPairs n s ↔ IsEvenPartition s p ∧ ∀ b ∈ p, b.card = 2 := by
  induction n generalizing s p with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hempty, enumPairs, even_empty_iff]
    intro h
    simp [h]
  | succ n ih =>
    by_cases hn : s.Nonempty
    · rw [enumPairs, dite_eq_left hn]
      generalize hi0 : s.min' hn = i
      have hi : i ∈ s := hi0 ▸ Finset.min'_mem _ hn
      constructor
      · intro h
        obtain ⟨j,hj,hp⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hj
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        have hsub : ({i,j} : ZetaBlock) ⊆ s := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hi
          · simpa using (Finset.mem_singleton.mp hk) ▸ hjs
        have hbcard : ({i,j} : ZetaBlock).card = 2 := by simp [hji.symm]
        have hsplit := Finset.card_sdiff_of_subset hsub
        rw [hbcard] at hsplit
        obtain ⟨hq, hc⟩ := (ih _ _ (by omega)).mp hq
        refine ⟨even_insert_block (by simp) hsub (by simp [hbcard]) hq, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hbcard
        · exact hc b hb
      · rintro ⟨hp,hc⟩
        obtain ⟨b,⟨hbp,hib⟩,_⟩ := hp.2 i hi
        have hc2 := hc b hbp
        obtain ⟨j,hj,hbij⟩ : ∃ j ∈ s.erase i, b = {i,j} := by
          have hc1 : (b.erase i).card = 1 := by rw [Finset.card_erase_of_mem hib, hc2]
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
          have hje : j ∈ b.erase i := by simp [hj]
          refine ⟨j, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hje,
            (hp.1 b hbp).2.1 (Finset.mem_of_mem_erase hje)⟩, ?_⟩
          rw [← Finset.insert_erase hib, hj]
        have hsub := (hp.1 b hbp).2.1
        have hsplit := Finset.card_sdiff_of_subset hsub
        have hh := (ih (s \ b) (p.erase b) (by omega)).mpr
          ⟨even_erase_block hp hbp, fun u hu => hc u (Finset.mem_of_mem_erase hu)⟩
        apply Finset.mem_biUnion.mpr
        refine ⟨j,hj,Finset.mem_image.mpr ?_⟩
        rw [← hbij]
        exact ⟨p.erase b, hh, Finset.insert_erase hbp⟩
    · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [enumPairs, hs0, even_empty_iff]
      intro h
      simp [h]
