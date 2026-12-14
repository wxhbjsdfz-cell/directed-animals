import Wall.Limit
import Wall.Coordinates

/-!
# Half-plane directed animals with 2m children per vertex

The final statement counts actual finite sets of grid points satisfying
the directed-path and wall conditions. The variable n in the two OEIS
entries is one less than the number of points.
-/
open Finset PowerSeries
namespace Wall

/-- Explicit ordinary generating function in the indexing of the question. -/
noncomputable def counts (m : ℕ) : Series :=
  PowerSeries.mk fun n => ((family m (n+1)).card : ℚ)

theorem P_as_counts {m : ℕ} (hm : 0 < m) :
    P m = 1 + X * counts m := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, P_const]
  | succ n =>
    rw [coeff_root, map_add, coeff_one, if_neg (by omega), zero_add]
    rw [← pow_one (X : Series), coeff_X_pow_mul, counts, coeff_mk, family_card hm]

/-- A direct statement using only the family of point sets and a formal series. -/
theorem answer {m : ℕ} (hm : 0 < m) :
    (∀ (C : Patch) (n : ℕ), C ∈ family m n ↔ IsAnimal m C ∧ C.card = n) ∧
    (∃! Q : Series, constantCoeff Q = 1 ∧ Q^2 = 1 + X + X * Q^(2*m+1)) ∧
    (∀ Q : Series, constantCoeff Q = 1 → Q^2 = 1 + X + X * Q^(2*m+1) →
      ∀ n : ℕ, coeff (n+1) Q = ((family m (n+1)).card : ℚ)) := by
  refine ⟨fun _ _ => mem_family hm,
    ⟨P m, ⟨P_const m, equation m hm⟩, fun _ h => unique m hm h.1 h.2⟩, ?_⟩
  intro Q hq he n
  rw [unique m hm hq he, family_card hm, coeff_root]

theorem counts_equation {m : ℕ} (hm : 0 < m) :
    (2 + X * counts m) * counts m = 1 + (1 + X * counts m) ^ (2*m+1) := by
  have h := equation m hm
  rw [P_as_counts hm] at h
  apply PowerSeries.X_pow_mul_cancel (k := 1)
  calc
    _ = (1 + X * counts m)^2 - 1 := by ring
    _ = _ := by rw [h]; ring

/-- A way of checking the polynomial form given in each OEIS entry. -/
theorem counts_fixed {m : ℕ} (hm : 0 < m) (B : Series)
    (hB : (2 + X * counts m) * B = 1 + (1 + X * counts m) ^ (2*m+1)) :
    counts m = B := by
  let D := 2 + X * counts m
  have hd : constantCoeff D ≠ 0 := by
    unfold D
    rw [show (2 : Series) = 1 + 1 by ring, map_add, map_add, map_one, map_mul, constantCoeff_X]
    norm_num
  have h : D * counts m = D * B := (counts_equation hm).trans hB.symm
  have h' := congrArg (fun t : Series => D⁻¹ * t) h
  change D⁻¹ * (D * counts m) = D⁻¹ * (D * B) at h'
  rwa [← mul_assoc, ← mul_assoc, PowerSeries.inv_mul_cancel _ hd, one_mul, one_mul] at h'

end Wall
