import ZetaSeparation
import ZetaSmallFiber

noncomputable def zetaIndex (p : ZetaPartition) : ℂ :=
  (zetaJoins.card : ℂ) / (zetaBelow p).card

def zetaWeight (p : ZetaPartition) : ℂ :=
  (-1 : ℂ) ^ (p.card - 1) * (Nat.factorial (p.card - 1) : ℂ)

theorem zeta_joins_count : zetaJoins.card = 105 := by
  rw [zetaJoins_as_pairs, zetaPair_card]

theorem zeta_witness_below_count : (zetaBelow zetaWitness).card = 9 := by
  classical
  have h : zetaBelow zetaWitness = (enumPairs 4 Finset.univ).filter (fun p => zetaPairSide p) := by
    unfold zetaBelow
    rw [zetaJoins_as_pairs]
    ext p
    simp only [Finset.mem_filter, zetaPairSide_iff]
  rw [h, zetaPairWitness_card]

theorem zeta_witness_index : zetaIndex zetaWitness = (35 : ℂ)/3 := by
  norm_num [zetaIndex,zeta_joins_count,zeta_witness_below_count]

theorem zeta_index_fiber (p : ZetaPartition) (hp : p ∈ zetaPartitions)
    (hi : zetaIndex p = (35 : ℂ)/3) : p.card = 2 := by
  have hpart := (zetaPartitions_iff _).mp hp
  have hden : (zetaBelow p).card = 9 := by
    have h' : (105 : ℂ) / (zetaBelow p).card = (35 : ℂ) / 3 := by
      simpa [zetaIndex, zeta_joins_count] using hi
    have hne : ((zetaBelow p).card : ℂ) ≠ 0 := by
      intro he
      rw [he] at h'
      norm_num at h'
    have hscaled := (div_eq_iff hne).mp h'
    have hcomp : ((zetaBelow p).card : ℂ) = (9 : ℂ) := by
      linear_combination (-3 / 35 : ℂ) * hscaled
    exact_mod_cast hcomp
  have hle : p.card < 3 := by
    by_contra! h
    have hl := zeta_small_below hpart h
    omega
  have hne : 0 < p.card := by
    obtain ⟨b,hb,_⟩ := hpart.2 (0 : Fin 8) (Finset.mem_univ _)
    exact Finset.card_pos.mpr ⟨b,hb.1⟩
  by_contra h
  have hcard : p.card = 1 := by omega
  obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hcard
  have hfull : b = Finset.univ := by
    ext i
    obtain ⟨c,hc,_⟩ := hpart.2 i (Finset.mem_univ _)
    simpa using (Finset.mem_singleton.mp hc.1) ▸ hc.2
  have he : zetaBelow {b} = zetaJoins := by
    unfold zetaBelow
    ext t
    simp [zetaRefines, hfull]
  rw [he,zeta_joins_count] at hden
  contradiction

theorem zeta_not_nat (n : ℕ) : (n : ℂ) ≠ (35 : ℂ)/3 := by
  intro he
  have h := congrArg Complex.re ((eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).mp he)
  norm_num at h
  have hnat : n * 3 = 35 := by exact_mod_cast h
  omega

theorem zeta_no_expansion (N : ℕ) (f : ℕ → ℂ)
    (h : ∀ s : ℂ, ∑ p ∈ zetaPartitions, zetaWeight p * zetaIndex p ^ (-s) =
        ∑ m ∈ Finset.Icc 1 N, f m * (m : ℂ) ^ (-s)) : False := by
  classical
  let fiber := zetaPartitions.filter fun p => zetaIndex p = (35 : ℂ)/3
  have hz : ∑ p ∈ fiber, zetaWeight p = 0 :=
    zetaFiberWeight zetaPartitions (Finset.Icc 1 N) zetaWeight zetaIndex f
      (fun m => (m : ℂ)) ((35 : ℂ)/3) (fun n _ => zeta_not_nat n) h
  have hneg : ∑ p ∈ fiber, zetaWeight p = ∑ _ ∈ fiber, (-1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hc := zeta_index_fiber p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    norm_num [zetaWeight,hc]
  have hpos : 0 < fiber.card := Finset.card_pos.mpr
    ⟨zetaWitness, Finset.mem_filter.mpr ⟨(zetaPartitions_iff _).mpr zetaWitness_isEven,zeta_witness_index⟩⟩
  rw [hneg, Finset.sum_const, nsmul_eq_mul] at hz
  have hzero : fiber.card = 0 := by
    have he : (fiber.card : ℂ) = 0 := (mul_eq_zero.mp hz).resolve_right (by norm_num)
    exact_mod_cast he
  omega
