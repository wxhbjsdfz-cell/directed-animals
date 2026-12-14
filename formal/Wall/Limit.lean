import Wall.Interval
import Mathlib.Algebra.Ring.GeomSum

/-!
# Coefficientwise passage from a strip to the wall

At order k the effect of replacing the half-line by a finite interval
vanishes when the current layer has a margin greater than 2mk. All ratios
are handled by cross multiplication.
-/
open Finset PowerSeries
namespace Wall

/-- The exact bound used for comparing a coefficient to a finite gas moment. -/
theorem stabilise (m N k : ℕ) (S : Layer) (hs : Flat S)
    (hw : ∀ a ∈ S, a + 2*m*k < N) :
    coeff k (A m S * Z m (range N)) =
      coeff k ((-1 : Series)^S.card * M m (range N) S) := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases he : S = ∅
    · subst S
      simp
    have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hi : S ⊆ range N := by
      intro a ha
      have := hw a ha
      exact mem_range.mpr (by omega)
    rw [A_rec m he, gas_rec hi (free_flat m hs), mul_assoc, coeff_X_pow_mul',
        coeff_X_pow_mul']
    split
    · rw [sum_mul, map_sum, map_sum]
      apply sum_congr rfl
      intro T ht
      have hsub := mem_powerset.mp ht
      have hk : k - S.card < k := by omega
      apply ih _ hk T (flat_next hs hsub)
      intro b hb
      obtain ⟨a, ha, hab⟩ := mem_nbr.mp (hsub hb)
      have hstep := hab.2.2
      have hbound := hw a ha
      have hmul := Nat.mul_le_mul_left (2*m) (show k - S.card + 1 ≤ k by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · rfl

/-- Equality through order k, inclusive. -/
def Agree (k : ℕ) (f g : Series) : Prop := ∀ j ≤ k, coeff j f = coeff j g

variable {f g h u v : Series} {k : ℕ}

theorem Agree.refl (k : ℕ) (f : Series) : Agree k f f := fun _ _ => rfl

theorem Agree.trans (h₁ : Agree k f g) (h₂ : Agree k g h) : Agree k f h :=
  fun j hj => (h₁ j hj).trans (h₂ j hj)

theorem Agree.add (h₁ : Agree k f g) (h₂ : Agree k u v) : Agree k (f + u) (g + v) := by
  intro j hj
  rw [map_add, map_add, h₁ j hj, h₂ j hj]

theorem Agree.mul (h₁ : Agree k f g) (h₂ : Agree k u v) : Agree k (f * u) (g * v) := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := mem_antidiagonal.mp hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

theorem Agree.cancel (h₁ : Agree k (f * u) (g * u)) (hu : constantCoeff u ≠ 0) :
    Agree k f g := by
  have h₂ := h₁.mul (Agree.refl k u⁻¹)
  rwa [mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one, mul_one] at h₂

/-- Add the empty object to the series of animals rooted on the wall. -/
noncomputable def P (m : ℕ) : Series := 1 + A m {0}

theorem wall_step (m N k : ℕ) (hw : 2*m*k < N) :
    Agree k (P m * Z m (range N)) (Z m (range (N-1))) := by
  intro j hj
  have hmul := Nat.mul_le_mul_left (2*m) hj
  have he := stabilise m N j {0} (by simp [Flat]) (by
    intro a ha
    rw [mem_singleton] at ha
    omega)
  rw [card_singleton, pow_one, neg_one_mul] at he
  rw [P, add_mul, one_mul, map_add, he, map_neg, ← strip_one m N]
  have h := congrArg (coeff j) (Z_delete m (range N) 0)
  rw [map_add] at h
  rw [h]
  ring

/-- The product of d adjacent ratios telescopes at every fixed precision. -/
theorem telescope (m N k d : ℕ) (hw : 2*m*k + d ≤ N) :
    Agree k (P m ^ d * Z m (range N)) (Z m (range (N-d))) := by
  induction d with
  | zero => simpa using Agree.refl k (Z m (range N))
  | succ d ih =>
    have h₁ := (Agree.refl k (P m)).mul (ih (by omega))
    have h₂ := wall_step m (N-d) k (by omega)
    rw [pow_succ', mul_assoc, show N - d.succ = N - d - 1 by omega]
    exact h₁.trans h₂

theorem P_const (m : ℕ) : constantCoeff (P m) = 1 := by
  rw [P, map_add, map_one, A_rec m (show ({0} : Layer) ≠ ∅ by simp)]
  simp

/-- Algebraic equation for all positive even outdegrees. -/
theorem equation (m : ℕ) (hm : 0 < m) :
    P m ^ 2 = 1 + X + X * P m ^ (2*m + 1) := by
  ext k
  let N := 2*m*k + (2*m+1)
  let ZN := Z m (range N)
  have hrec := Z_rec (N := N) hm (by unfold N; omega)
  have hmz : (1 + X) * z = -(X : Series) := by
    calc
      _ = (1 + X) * (1 + z) - (1 + X) := by ring
      _ = _ := by rw [z_id]; ring
  have hrec' : Z m (range (N-2)) =
      (1 + X) * ZN + X * Z m (range (N-(2*m+1))) := by
    unfold ZN
    rw [hrec, mul_add, ← mul_assoc, z_id, ← mul_assoc (1 + X) z, hmz]
    ring
  have ha := telescope m N k 2 (by unfold N; omega)
  have hb := telescope m N k (2*m+1) le_rfl
  have hc := (Agree.refl k ((1 + X) * ZN)).add ((Agree.refl k X).mul hb)
  rw [← hrec', ← mul_assoc, ← add_mul] at hc
  have hd : Agree k (P m ^ 2 * ZN) ((1 + X + X * P m ^ (2*m+1)) * ZN) :=
    ha.trans (fun j hj => (hc j hj).symm)
  exact hd.cancel (by simp [ZN, Z_const]) k le_rfl

/-- A solution with constant term 1 is necessarily the animal series. -/
theorem unique (m : ℕ) (hm : 0 < m) {Q : Series} (hQ : constantCoeff Q = 1)
    (he : Q^2 = 1 + X + X * Q^(2*m+1)) : Q = P m := by
  obtain ⟨D, hD⟩ := sub_dvd_pow_sub_pow Q (P m) (2*m+1)
  let U := Q + P m - X * D
  have hu : constantCoeff U ≠ 0 := by
    norm_num [U, hQ, P_const]
  have hzero : (Q - P m) * U = 0 := by
    calc
      _ = Q^2 - P m^2 - X * ((Q - P m) * D) := by unfold U; ring
      _ = 0 := by rw [← hD, he, equation m hm]; ring
  have h := congrArg (fun y : Series => y * U⁻¹) hzero
  change (Q - P m) * U * U⁻¹ = 0 * U⁻¹ at h
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one, zero_mul] at h
  exact sub_eq_zero.mp h

theorem coeff_root (m n : ℕ) :
    coeff (n+1) (P m) = ((animals m {0} (n+1)).card : ℚ) := by
  rw [P, map_add, coeff_one, coeff_A]
  simp

end Wall
