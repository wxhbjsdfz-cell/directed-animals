import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Directed animals represented by their nonempty horizontal layers

The horizontal coordinate used here is h = (2m-1)j - 2i.  We work on the
nonnegative half-line, so omitting vertices with negative h imposes the wall.
-/
open Finset PowerSeries
namespace Wall

abbrev Layer := Finset ℕ
abbrev Series := PowerSeries ℚ

def Adj (m a b : ℕ) : Prop :=
  a % 2 ≠ b % 2 ∧ a < b + 2*m ∧ b < a + 2*m

instance (m a b : ℕ) : Decidable (Adj m a b) := by unfold Adj; infer_instance

theorem adj_swap {m a b : ℕ} (h : Adj m a b) : Adj m b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

/-- An arc in wall coordinates is exactly one of the allowed lattice steps. -/
theorem adj_iff_step {m a b : ℕ} :
    Adj m a b ↔ ∃ k < 2*m, b + 2*k + 1 = a + 2*m := by
  unfold Adj
  constructor
  · intro h
    refine ⟨(a + 2*m - b - 1) / 2, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, he⟩
    omega

def nbr (m : ℕ) (S : Layer) : Layer :=
  (range (S.sup id + 2*m)).filter fun b => ∃ a ∈ S, Adj m a b

@[simp] theorem mem_nbr {m b : ℕ} {S : Layer} :
    b ∈ nbr m S ↔ ∃ a ∈ S, Adj m a b := by
  simp only [nbr, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨a, ha, hab⟩
  have h : a ≤ S.sup id := le_sup (f := id) ha
  exact lt_of_lt_of_le hab.2.2 (Nat.add_le_add_right h _)

/-- A single horizontal layer occupies just one parity class. -/
def Flat (S : Layer) : Prop := ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2

theorem flat_next {m : ℕ} {S T : Layer} (h : Flat S) (ht : T ⊆ nbr m S) :
    Flat T := by
  intro a ha b hb
  obtain ⟨c, hc, hca⟩ := mem_nbr.mp (ht ha)
  obtain ⟨d, hd, hdb⟩ := mem_nbr.mp (ht hb)
  have := h c hc d hd
  have := hca.1
  have := hdb.1
  omega

/-- All lists of layers of total size n whose first layer is S.
The empty list represents stopping with no vertices left. -/
def animals (m : ℕ) (S : Layer) (n : ℕ) : Finset (List Layer) :=
  if _hs : S = ∅ then
    if n = 0 then {[]} else ∅
  else if S.card ≤ n then
    ((nbr m S).powerset.biUnion fun T => animals m T (n - S.card)).image (List.cons S)
  else ∅
termination_by n
decreasing_by
  have : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr _hs)
  omega

def first (L : List Layer) : Layer := L.headD ∅

theorem first_eq {m n : ℕ} {S : Layer} {L : List Layer} (h : L ∈ animals m S n) :
    first L = S := by
  rw [animals] at h
  split at h
  · subst S
    split at h
    · rw [mem_singleton] at h
      subst L
      rfl
    · simp at h
  · split at h
    · obtain ⟨_, _, rfl⟩ := mem_image.mp h
      rfl
    · simp at h

/-- A nonrecursive specification of the finite lists, apart from list traversal.
No parent is chosen when a site has several possible parents. -/
def valid (m : ℕ) : List Layer → Prop
  | [] => True
  | S :: L => S ≠ ∅ ∧ first L ⊆ nbr m S ∧ valid m L

def size : List Layer → ℕ
  | [] => 0
  | S :: L => S.card + size L

theorem mem_animals {m n : ℕ} {S : Layer} {L : List Layer} :
    L ∈ animals m S n ↔ first L = S ∧ size L = n ∧ valid m L := by
  induction L generalizing S n with
  | nil =>
    rw [animals]
    by_cases hs : S = ∅
    · subst S
      by_cases hn : n = 0 <;> simp [first, size, valid, eq_comm, hn]
    · by_cases hn : S.card ≤ n <;> simp [hs, first, List.headD, size, valid, Ne.symm hs, hn]
  | cons T L ih =>
    constructor
    · intro h
      have hf : T = S := first_eq h
      subst S
      rw [animals] at h
      split at h
      · split at h <;> simp at h
      · rename_i hn
        split at h
        · obtain ⟨K, hk, he⟩ := mem_image.mp h
          have : K = L := (List.cons.inj he).2
          subst K
          obtain ⟨U, hu, hm⟩ := mem_biUnion.mp hk
          obtain ⟨rfl, hw, hv⟩ := ih.mp hm
          exact ⟨rfl, by rw [size]; omega, hn, mem_powerset.mp hu, hv⟩
        · simp at h
    · rintro ⟨hf, hw, hn, hs, hv⟩
      change T = S at hf
      subst S
      rw [size] at hw
      rw [animals, dif_neg hn, if_pos (by omega)]
      refine mem_image.mpr ⟨L, mem_biUnion.mpr ⟨first L, mem_powerset.mpr hs, ?_⟩, rfl⟩
      exact ih.mpr ⟨rfl, by omega, hv⟩

noncomputable def A (m : ℕ) (S : Layer) : Series :=
  PowerSeries.mk fun n => ((animals m S n).card : ℚ)

@[simp] theorem coeff_A (m n : ℕ) (S : Layer) :
    coeff n (A m S) = ((animals m S n).card : ℚ) := by
  rw [A, coeff_mk]

@[simp] theorem A_empty (m : ℕ) : A m ∅ = 1 := by
  ext n
  rw [coeff_A, animals, coeff_one]
  by_cases hn : n = 0 <;> simp [hn]

theorem A_rec (m : ℕ) {S : Layer} (hs : S ≠ ∅) :
    A m S = X ^ S.card * ∑ T ∈ (nbr m S).powerset, A m T := by
  ext n
  rw [coeff_A, animals, dif_neg hs, coeff_X_pow_mul']
  by_cases h : S.card ≤ n
  · rw [if_pos h, if_pos h, card_image_of_injective _ (by
        intro a b he; exact (List.cons.inj he).2), card_biUnion]
    · simp [map_sum, Nat.cast_sum]
    · apply Finset.pairwiseDisjoint_iff.mpr
      intro T _ U _ h
      obtain ⟨L, hL⟩ := h
      exact (first_eq (mem_inter.mp hL).1).symm.trans (first_eq (mem_inter.mp hL).2)
  · simp [h]

end Wall
