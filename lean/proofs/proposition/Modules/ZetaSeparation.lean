import Mathlib

open Polynomial

theorem zetaPolynomialTest {α β : Type} (P : Finset α) (Q : Finset β)
    (w x : α → ℂ) (v y : β → ℂ)
    (h : ∀ n : ℕ, ∑ i ∈ P, w i * x i ^ n = ∑ j ∈ Q, v j * y j ^ n)
    (p : ℂ[X]) :
    ∑ i ∈ P, w i * p.eval (x i) = ∑ j ∈ Q, v j * p.eval (y j) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Q)]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = p.coeff n * ∑ i ∈ P, w i * x i ^ n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = p.coeff n * ∑ j ∈ Q, v j * y j ^ n := by rw [h n]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem zetaFiberWeight {α β : Type} (P : Finset α) (Q : Finset β)
    (w x : α → ℂ) (v y : β → ℂ) (a : ℂ)
    (hy : ∀ j ∈ Q, y j ≠ a)
    (h : ∀ s : ℂ, ∑ i ∈ P, w i * x i ^ (-s) = ∑ j ∈ Q, v j * y j ^ (-s)) :
    ∑ i ∈ P.filter (fun i => x i = a), w i = 0 := by
  classical
  let T := (P.image x ∪ Q.image y).erase a
  let p : ℂ[X] := ∏ b ∈ T, (X - C b)
  have heval (b : ℂ) : p.eval b = ∏ c ∈ T, (b - c) := by
    simp [p, Polynomial.eval_prod]
  have hz (b : ℂ) (hb : b ∈ T) : p.eval b = 0 := by
    rw [heval]
    exact Finset.prod_eq_zero hb (sub_self b)
  have hne : p.eval a ≠ 0 := by
    rw [heval]
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
  have hm (n : ℕ) : ∑ i ∈ P, w i * x i ^ n = ∑ j ∈ Q, v j * y j ^ n := by
    simpa only [neg_neg, Complex.cpow_natCast] using h (-(n : ℂ))
  have he := zetaPolynomialTest P Q w x v y hm p
  have hright : ∑ j ∈ Q, v j * p.eval (y j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz _ (Finset.mem_erase.mpr ⟨hy j hj, Finset.mem_union_right _ (Finset.mem_image_of_mem y hj)⟩), mul_zero]
  have hleft : ∑ i ∈ P, w i * p.eval (x i) =
      ∑ i ∈ P.filter (fun i => x i = a), w i * p.eval a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : x i = a
    · simp [hp]
    rw [ite_eq_right (by exact hp), hz _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)⟩),
      mul_zero]
  rw [hright, hleft, ← Finset.sum_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hne
