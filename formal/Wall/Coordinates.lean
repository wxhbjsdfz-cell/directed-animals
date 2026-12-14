import Wall.Points

/-!
# A bijection with the finite sets in the question

All coordinates are nonnegative integers. This loses nothing, since paths
from (0,0) use increments (k,1) with k nonnegative. The two changes of
coordinates are proved inverse on their legal domains, so natural-number
subtraction cannot accidentally identify sites.
-/
open Finset
namespace Wall

inductive Path (m : ℕ) (C : Patch) : Cell → Prop where
  | root (h : (0, 0) ∈ C) : Path m C (0, 0)
  | step {i j k : ℕ} (h : Path m C (i, j)) (hk : k < 2*m)
      (ht : (i+k, j+1) ∈ C) : Path m C (i+k, j+1)

theorem Path.ends {m : ℕ} {C : Patch} {p : Cell} (h : Path m C p) : p ∈ C := by
  cases h with
  | root h => exact h
  | step _ _ h => exact h

def IsAnimal (m : ℕ) (C : Patch) : Prop :=
  (0, 0) ∈ C ∧ ∀ i j, (i, j) ∈ C → 2*i ≤ (2*m-1)*j ∧ Path m C (i, j)

def intoWall (m : ℕ) (p : Cell) : Cell := ((2*m-1)*p.2 - 2*p.1, p.2)
def intoGrid (m : ℕ) (p : Cell) : Cell := (((2*m-1)*p.2 - p.1)/2, p.2)
def grid (m : ℕ) (L : List Layer) : Patch := (cells L).image (intoGrid m)
def family (m n : ℕ) : Finset Patch := (animals m {0} n).image (grid m)

theorem recover_grid {m i j a : ℕ} (h : a + 2*i = (2*m-1)*j) :
    intoGrid m (a, j) = (i, j) := by
  exact Prod.ext (show ((2*m-1)*j - a)/2 = i by omega) rfl

theorem recover_wall {m i j a : ℕ} (h : a + 2*i = (2*m-1)*j) :
    intoWall m (i, j) = (a, j) := by
  exact Prod.ext (show (2*m-1)*j - 2*i = a by omega) rfl

/-- Increasing j by 1 makes the horizontal change agree with a step k. -/
theorem row_paths {m : ℕ} (hm : 0 < m) {L : List Layer}
    (hv : valid m L) (hf : first L = {0}) (a j : ℕ) (ha : (a, j) ∈ cells L) :
    ∃ i, a + 2*i = (2*m-1)*j ∧ Path m (grid m L) (i, j) := by
  induction j generalizing a with
  | zero =>
    have h0 := zero_row.mp ha
    rw [hf, mem_singleton] at h0
    subst a
    refine ⟨0, by simp, .root ?_⟩
    exact mem_image.mpr ⟨(0, 0), ha, by simp [intoGrid]⟩
  | succ j ih =>
    obtain ⟨b, hb, hba⟩ := cells_fed hv a j ha
    obtain ⟨u, hu, hpath⟩ := ih b hb
    obtain ⟨k, hk, he⟩ := adj_iff_step.mp hba
    have h' : a + 2*(u+k) = (2*m-1)*(j+1) := by
      rw [Nat.mul_succ]
      omega
    exact ⟨u+k, h', .step hpath hk (mem_image.mpr ⟨(a, j+1), ha, recover_grid h'⟩)⟩

theorem image_inverse {U : Patch} {f g : Cell → Cell}
    (h : ∀ p ∈ U, g (f p) = p) : (U.image f).image g = U := by
  rw [image_image]
  exact (image_congr (g := id) (fun p hp => h p hp)).trans image_id

theorem card_inverse {U : Patch} {f g : Cell → Cell}
    (h : ∀ p ∈ U, g (f p) = p) : (U.image f).card = U.card := by
  apply card_image_of_injOn
  intro a ha b hb he
  exact (h a ha).symm.trans ((congrArg g he).trans (h b hb))

theorem wall_inverse {m : ℕ} (hm : 0 < m) {L : List Layer}
    (hv : valid m L) (hf : first L = {0}) :
    ∀ p ∈ cells L, intoWall m (intoGrid m p) = p := by
  rintro ⟨a, j⟩ ha
  obtain ⟨i, h, _⟩ := row_paths hm hv hf a j ha
  rw [recover_grid h, recover_wall h]

theorem grid_inverse {m : ℕ} {C : Patch} (hc : IsAnimal m C) :
    ∀ p ∈ C, intoGrid m (intoWall m p) = p := by
  rintro ⟨i, j⟩ hp
  have h := (hc.2 i j hp).1
  exact recover_grid (Nat.sub_add_cancel h)

theorem grid_legal {m : ℕ} (hm : 0 < m) {L : List Layer}
    (hv : valid m L) (hf : first L = {0}) : IsAnimal m (grid m L) := by
  constructor
  · exact mem_image.mpr ⟨(0, 0), zero_row.mpr (by simp [hf]), by simp [intoGrid]⟩
  · intro i j hp
    obtain ⟨⟨a, b⟩, ha, he⟩ := mem_image.mp hp
    obtain ⟨u, hu, hpath⟩ := row_paths hm hv hf a b ha
    rw [recover_grid hu] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, hpath⟩

theorem grid_fed {m : ℕ} (hm : 0 < m) {C : Patch} (hc : IsAnimal m C) :
    Fed m (C.image (intoWall m)) := by
  intro a j ha
  obtain ⟨⟨i, l⟩, hi, he⟩ := mem_image.mp ha
  have hl : l = j+1 := (Prod.mk.inj he).2
  subst l
  have hpath := (hc.2 i (j+1) hi).2
  have hiw := (hc.2 i (j+1) hi).1
  have hcoord : (2*m-1)*(j+1) - 2*i = a := (Prod.mk.inj he).1
  have hprev : ∃ u k, (u, j) ∈ C ∧ k < 2*m ∧ i = u+k := by
    generalize hi' : (i, j+1) = p at hpath
    cases hpath with
    | root => simp at hi'
    | @step u l k hp hk _ =>
      simp only [Prod.mk.injEq, Nat.succ.injEq] at hi'
      exact ⟨u, k, hi'.2.symm ▸ hp.ends, hk, hi'.1⟩
  obtain ⟨u, k, hu, hk, rfl⟩ := hprev
  have huw := (hc.2 u j hu).1
  refine ⟨(2*m-1)*j - 2*u, mem_image.mpr ⟨(u, j), hu, rfl⟩,
    adj_iff_step.mpr ⟨k, hk, ?_⟩⟩
  rw [Nat.mul_succ] at hcoord hiw
  omega

theorem grid_inj {m n : ℕ} (hm : 0 < m) : Set.InjOn (grid m) ↑(animals m {0} n) := by
  intro L hL K hK he
  obtain ⟨hl, _, vl⟩ := mem_animals.mp hL
  obtain ⟨hk, _, vk⟩ := mem_animals.mp hK
  have h := congrArg (Finset.image (intoWall m)) he
  unfold grid at h
  rw [image_inverse (wall_inverse hm vl hl), image_inverse (wall_inverse hm vk hk)] at h
  exact cells_injective vl vk h

theorem family_card {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (family m n).card = (animals m {0} n).card := card_image_of_injOn (grid_inj hm)

theorem mem_family {m n : ℕ} (hm : 0 < m) {C : Patch} :
    C ∈ family m n ↔ IsAnimal m C ∧ C.card = n := by
  constructor
  · intro h
    obtain ⟨L, hl, rfl⟩ := mem_image.mp h
    obtain ⟨hf, hs, hv⟩ := mem_animals.mp hl
    exact ⟨grid_legal hm hv hf, (card_inverse (wall_inverse hm hv hf)).trans
      ((cells_size L).trans hs)⟩
  · rintro ⟨hc, hn⟩
    let U := C.image (intoWall m)
    have hb : ∀ a j, (a, j) ∈ U → j < U.sup Prod.snd + 1 :=
      fun _ _ h => Nat.lt_succ_of_le (le_sup (f := Prod.snd) h)
    obtain ⟨L, hv, he⟩ := realise (grid_fed hm hc) hb
    have h0 : first L = {0} := by
      ext a
      rw [← zero_row, he, mem_singleton]
      constructor
      · intro ha
        obtain ⟨⟨i, j⟩, _, hi⟩ := mem_image.mp ha
        have hj : j = 0 := (Prod.mk.inj hi).2
        subst j
        simpa [intoWall] using (Prod.mk.inj hi).1.symm
      · rintro rfl
        exact mem_image.mpr ⟨(0, 0), hc.1, by simp [intoWall]⟩
    have hs : size L = n := by
      rw [← cells_size, he, card_inverse (grid_inverse hc), hn]
    exact mem_image.mpr ⟨L, mem_animals.mpr ⟨h0, hs, hv⟩, by
      rw [grid, he, image_inverse (grid_inverse hc)]⟩

end Wall
