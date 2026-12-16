import EvenMatchings

theorem even_all_pair_iff {p : ZetaPartition} (hp : IsEvenPartition Finset.univ p) :
    p.card = 4 ↔ ∀ b ∈ p, b.card = 2 := by
  have hs := even_card_eq_sum hp
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  have h2 (b : ZetaBlock) (hb : b ∈ p) : 2 ≤ b.card := by
    have hn := (hp.1 b hb).1.card_pos
    have hm := (hp.1 b hb).2.2
    omega
  constructor
  · intro h b hb
    by_contra hne
    have hsumrest : ∑ x ∈ p.erase b, (2 : ℕ) ≤ ∑ x ∈ p.erase b, x.card :=
      Finset.sum_le_sum fun x hx => h2 x (Finset.mem_of_mem_erase hx)
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_erase_of_mem hb, h] at hsumrest
    have hd := Finset.sum_erase_add (s := p) (f := fun x => x.card) hb
    have hn := h2 b hb
    omega
  · intro h
    rw [Finset.sum_congr rfl h] at hs
    simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hs
    omega

theorem zetaJoins_as_pairs : zetaJoins = enumPairs 4 Finset.univ := by
  ext p
  rw [zeta_join_iff, zetaPartitions_iff, enumPairs_iff _ _ _ (by simp)]
  exact and_congr_right even_all_pair_iff

theorem zetaPair_card : (enumPairs 4 (Finset.univ : ZetaBlock)).card = 105 := by
  decide +kernel

def zetaBlockLeft : ZetaBlock := {0,1,2,3}
def zetaBlockRight : ZetaBlock := {4,5,6,7}
def zetaWitness : ZetaPartition := {zetaBlockLeft,zetaBlockRight}

theorem zetaWitness_isEven : IsEvenPartition Finset.univ zetaWitness := by
  change (∀ b ∈ zetaWitness, b.Nonempty ∧ b ⊆ Finset.univ ∧ 2 ∣ b.card) ∧ _
  constructor
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · decide
    · obtain rfl := Finset.mem_singleton.mp hb
      decide
  · intro i _
    fin_cases i
    all_goals
      first
      | refine ⟨zetaBlockLeft, by decide, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb.1 with rfl | hb'
        · rfl
        · have he := Finset.mem_singleton.mp hb'
          subst b
          exact False.elim ((by decide : _ ∉ zetaBlockRight) hb.2)
      | refine ⟨zetaBlockRight, by decide, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb.1 with rfl | hb'
        · exact False.elim ((by decide : _ ∉ zetaBlockLeft) hb.2)
        · exact Finset.mem_singleton.mp hb'

def zetaPairSide (p : ZetaPartition) : Prop :=
  ∀ b ∈ p, b ⊆ zetaBlockLeft ∨ b ⊆ zetaBlockRight

instance (p : ZetaPartition) : Decidable (zetaPairSide p) := by
  unfold zetaPairSide
  infer_instance

theorem zetaPairWitness_card :
    ((enumPairs 4 (Finset.univ : ZetaBlock)).filter fun p => zetaPairSide p).card = 9 := by
  decide +kernel

theorem zetaPairSide_iff (p : ZetaPartition) : zetaPairSide p ↔ zetaRefines p zetaWitness := by
  simp only [zetaPairSide, zetaRefines, zetaWitness, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h b hb
    rcases h b hb with hl | hr
    · exact ⟨_,Or.inl rfl,hl⟩
    · exact ⟨_,Or.inr rfl,hr⟩
  · intro h b hb
    obtain ⟨c, rfl | rfl, hc⟩ := h b hb
    · exact Or.inl hc
    · exact Or.inr hc
