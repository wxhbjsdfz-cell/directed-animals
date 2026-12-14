import Wall.Layers

/-!
# From lists of layers to finite sets of lattice points

The goal is an exact characterisation in the original (i,j) coordinates.
A directed path uses one of the 2m horizontal increments at every step.
-/
open Finset
namespace Wall

abbrev Cell := ℕ × ℕ
abbrev Patch := Finset Cell

def liftRow (p : Cell) : Cell := (p.1, p.2+1)

def cells : List Layer → Patch
  | [] => ∅
  | S :: L => S.image (fun a => (a, 0)) ∪ (cells L).image liftRow

@[simp] theorem zero_row {L : List Layer} {a : ℕ} :
    (a, 0) ∈ cells L ↔ a ∈ first L := by
  cases L with
  | nil => simp [first, cells, List.headD]
  | cons S L => simp [cells, first, List.headD, liftRow]

@[simp] theorem next_row {S : Layer} {L : List Layer} {a j : ℕ} :
    (a, j+1) ∈ cells (S :: L) ↔ (a, j) ∈ cells L := by
  simp [cells, liftRow, Prod.ext_iff]

theorem cells_size (L : List Layer) : (cells L).card = size L := by
  induction L with
  | nil => simp [cells, size]
  | cons S L ih =>
    rw [cells, size, card_union_of_disjoint]
    · rw [card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1),
        card_image_of_injective _ (by
          rintro ⟨a, b⟩ ⟨c, d⟩; simp [liftRow]), ih]
    · apply disjoint_left.mpr
      intro p hp hp'
      obtain ⟨a, _, rfl⟩ := mem_image.mp hp
      simp [liftRow] at hp'

theorem cells_injective {L K : List Layer} (hL : valid m L) (hK : valid m K)
    (he : cells L = cells K) : L = K := by
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons S K =>
      exfalso
      apply hK.1
      ext a
      change a ∈ first (S :: K) ↔ _
      rw [← zero_row, ← he]
      simp [cells]
  | cons S L ih =>
    cases K with
    | nil =>
      exfalso
      apply hL.1
      ext a
      change a ∈ first (S :: L) ↔ _
      rw [← zero_row, he]
      simp [cells]
    | cons T K =>
      have hs : S = T := by
        ext a
        change a ∈ first (S :: L) ↔ a ∈ first (T :: K)
        rw [← zero_row, ← zero_row, he]
      have hl : cells L = cells K := by
        ext ⟨a, j⟩
        rw [← next_row (S := S), ← next_row (S := T) (L := K), he]
      rw [hs, ih hL.2.2 hK.2.2 hl]

/-- Every site above row zero has a parent in the preceding row. -/
def Fed (m : ℕ) (U : Patch) : Prop :=
  ∀ a j, (a, j+1) ∈ U → ∃ b, (b, j) ∈ U ∧ Adj m b a

theorem cells_fed {m : ℕ} {L : List Layer} (hv : valid m L) : Fed m (cells L) := by
  induction L with
  | nil => simp [Fed, cells]
  | cons S L ih =>
    intro a j h
    have ht := next_row.mp h
    cases j with
    | zero =>
      obtain ⟨b, hb, hba⟩ := mem_nbr.mp (hv.2.1 (zero_row.mp ht))
      exact ⟨b, zero_row.mpr hb, hba⟩
    | succ j =>
      obtain ⟨b, hb, hba⟩ := ih hv.2.2 a j ht
      exact ⟨b, next_row.mpr hb, hba⟩

def bottom (U : Patch) : Layer := (U.filter (fun p => p.2 = 0)).image Prod.fst
def dropRow (U : Patch) : Patch :=
  (U.filter (fun p => 0 < p.2)).image (fun p => (p.1, p.2-1))

@[simp] theorem mem_bottom {U : Patch} {a : ℕ} : a ∈ bottom U ↔ (a, 0) ∈ U := by
  simp [bottom]

@[simp] theorem mem_drop {U : Patch} {a j : ℕ} :
    (a, j) ∈ dropRow U ↔ (a, j+1) ∈ U := by
  constructor
  · intro h
    obtain ⟨⟨b, k⟩, hb, he⟩ := mem_image.mp h
    obtain ⟨hbk, hk⟩ := mem_filter.mp hb
    change 0 < k at hk
    change (b, k-1) = (a, j) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rwa [show k - 1 + 1 = k by omega]
  · intro h
    exact mem_image.mpr ⟨(a, j+1), mem_filter.mpr ⟨h, Nat.succ_pos j⟩, rfl⟩

theorem fed_bottom {m : ℕ} {U : Patch} (hf : Fed m U) (hne : U ≠ ∅) :
    bottom U ≠ ∅ := by
  obtain ⟨⟨a, j⟩, ha⟩ := nonempty_iff_ne_empty.mpr hne
  induction j generalizing a with
  | zero => exact nonempty_iff_ne_empty.mp ⟨a, mem_bottom.mpr ha⟩
  | succ j ih =>
    obtain ⟨b, hb, _⟩ := hf a j ha
    exact ih b hb

/-- Reconstruct rows without gaps. The upper bound k is only for induction. -/
theorem realise {m k : ℕ} {U : Patch} (hf : Fed m U)
    (hb : ∀ a j, (a, j) ∈ U → j < k) :
    ∃ L, valid m L ∧ cells L = U := by
  induction k generalizing U with
  | zero =>
    refine ⟨[], trivial, ?_⟩
    ext ⟨a, j⟩
    simp [cells, show (a, j) ∉ U from fun h => Nat.not_lt_zero j (hb a j h)]
  | succ k ih =>
    by_cases he : U = ∅
    · exact ⟨[], trivial, he.symm⟩
    have hf' : Fed m (dropRow U) := by
      intro a j h
      obtain ⟨b, hb', had⟩ := hf a (j+1) (mem_drop.mp h)
      exact ⟨b, mem_drop.mpr hb', had⟩
    have hb' : ∀ a j, (a, j) ∈ dropRow U → j < k := by
      intro a j h
      exact Nat.lt_of_succ_lt_succ (hb a (j+1) (mem_drop.mp h))
    obtain ⟨L, hv, hl⟩ := ih hf' hb'
    refine ⟨bottom U :: L, ⟨fed_bottom hf he, ?_, hv⟩, ?_⟩
    · intro a ha
      rw [← zero_row, hl, mem_drop] at ha
      obtain ⟨b, h0, hba⟩ := hf a 0 ha
      exact mem_nbr.mpr ⟨b, mem_bottom.mpr h0, hba⟩
    · ext ⟨a, j⟩
      cases j with
      | zero => rw [zero_row]; exact mem_bottom
      | succ j => rw [next_row, hl, mem_drop]

end Wall
