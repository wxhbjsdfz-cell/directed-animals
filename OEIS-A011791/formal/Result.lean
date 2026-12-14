import Wall

/-! OEIS A011791, zero-based. The initial 1 of A259757 is at index 0. -/
open PowerSeries
namespace Wall

theorem A011791 :
    (∀ (C : Patch) (n : ℕ), C ∈ family 2 n ↔ IsAnimal 2 C ∧ C.card = n) ∧
    (∃! Q : Series, constantCoeff Q = 1 ∧ Q^2 = 1 + X + X * Q^5) ∧
    (∀ Q : Series, constantCoeff Q = 1 → Q^2 = 1 + X + X * Q^5 →
      ∀ n : ℕ, coeff (n+1) Q = ((family 2 (n+1)).card : ℚ)) :=
  answer (m := 2) (by decide)

theorem polynomial_four :
    counts 2 = 1 + 2 * X * counts 2 + 4 * X^2 * counts 2^2 +
      3 * X^3 * counts 2^3 + X^4 * counts 2^4 := by
  apply counts_fixed (by decide)
  ring

#print axioms A011791
#print axioms polynomial_four

end Wall
