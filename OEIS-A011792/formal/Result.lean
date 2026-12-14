import Wall

/-! OEIS A011792, zero-based. The initial 1 of A295537 is at index 0. -/
open PowerSeries
namespace Wall

theorem A011792 :
    (∀ (C : Patch) (n : ℕ), C ∈ family 3 n ↔ IsAnimal 3 C ∧ C.card = n) ∧
    (∃! Q : Series, constantCoeff Q = 1 ∧ Q^2 = 1 + X + X * Q^7) ∧
    (∀ Q : Series, constantCoeff Q = 1 → Q^2 = 1 + X + X * Q^7 →
      ∀ n : ℕ, coeff (n+1) Q = ((family 3 (n+1)).card : ℚ)) :=
  answer (m := 3) (by decide)

theorem polynomial_six :
    counts 3 = 1 + 3 * X * counts 3 + 9 * X^2 * counts 3^2 +
      13 * X^3 * counts 3^3 + 11 * X^4 * counts 3^4 +
      5 * X^5 * counts 3^5 + X^6 * counts 3^6 := by
  apply counts_fixed (by decide)
  ring

#print axioms A011792
#print axioms polynomial_six

end Wall
