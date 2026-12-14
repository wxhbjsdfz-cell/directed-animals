import Wall.Gas

/-!
# The partition function on an interval

After deleting the first two sites, a free configuration admits at least one
of them as an additional particle. It admits both separately precisely when
the next 2m-1 sites are empty.
-/
open Finset PowerSeries
namespace Wall

theorem adj_translate (m a b c : ℕ) :
    Adj m (c + a) (c + b) ↔ Adj m a b := by
  rw [adj_iff_step, adj_iff_step]
  simp only [add_assoc, add_right_inj]

theorem Z_shift (m a N : ℕ) :
    Z m (Ico a N) = Z m (range (N-a)) := by
  have hinj : Function.Injective (fun x : ℕ => a + x) := fun _ _ h => Nat.add_left_cancel h
  unfold Z
  symm
  apply sum_bij (fun I _ => I.image (fun x => a + x))
  · intro I hi
    obtain ⟨his, hif⟩ := mem_sets.mp hi
    refine mem_sets.mpr ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have := mem_range.mp (his hx)
      exact mem_Ico.mpr (by omega)
    · intro b hb c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      rw [adj_translate]
      exact hif x hx y hy
  · intro _ _ _ _ he
    exact Finset.image_injective hinj he
  · intro J hj
    obtain ⟨hjs, hjf⟩ := mem_sets.mp hj
    have hlow : ∀ b ∈ J, a + (b - a) = b :=
      fun b hb => Nat.add_sub_of_le (mem_Ico.mp (hjs hb)).1
    refine ⟨J.image (fun b => b - a), mem_sets.mpr ⟨?_, ?_⟩, ?_⟩
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have := mem_Ico.mp (hjs hx)
      exact mem_range.mpr (by omega)
    · intro b hb c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      rw [← adj_translate _ _ _ a, hlow x hx, hlow y hy]
      exact hjf x hx y hy
    · rw [image_image]
      exact (image_congr (g := id) (fun b hb => hlow b hb)).trans image_id
  · intro I _
    rw [card_image_of_injective _ hinj]

theorem strip_one (m N : ℕ) :
    Z m (range N \ {0}) = Z m (range (N - 1)) := by
  have : range N \ {0} = Ico 1 N := by
    ext b
    simp only [mem_range, mem_sdiff, mem_singleton, mem_Ico]
    omega
  rw [this, Z_shift]

/-- Of the two possible insertions, at least one is always available. -/
theorem strip_union (m N : ℕ) :
    sets m (Ico 2 N \ nbr m {0}) ∪ sets m (Ico 2 N \ nbr m {1}) =
      sets m (Ico 2 N) := by
  ext I
  simp only [mem_union, mem_sets, subset_sdiff]
  constructor
  · rintro (⟨⟨h, _⟩, hf⟩ | ⟨⟨h, _⟩, hf⟩) <;> exact ⟨h, hf⟩
  · rintro ⟨hs, hf⟩
    by_cases h : Disjoint I (nbr m {0})
    · exact Or.inl ⟨⟨hs, h⟩, hf⟩
    refine Or.inr ⟨⟨hs, disjoint_left.mpr ?_⟩, hf⟩
    obtain ⟨a, ha, h0⟩ := not_disjoint_iff.mp h
    intro b hb h1
    have hla := mem_Ico.mp (hs ha)
    have hlb := mem_Ico.mp (hs hb)
    simp only [mem_nbr, mem_singleton, exists_eq_left, Adj] at h0 h1
    apply hf a ha b hb
    unfold Adj
    omega

/-- Both insertions are available exactly for a free suffix. -/
theorem strip_inter {m : ℕ} (hm : 0 < m) (N : ℕ) :
    sets m (Ico 2 N \ nbr m {0}) ∩ sets m (Ico 2 N \ nbr m {1}) =
      sets m (Ico (2*m+1) N) := by
  have he : (Ico 2 N \ nbr m {0}) ∩ (Ico 2 N \ nbr m {1}) = Ico (2*m+1) N := by
    ext a
    simp only [mem_inter, mem_sdiff, mem_Ico, mem_nbr, mem_singleton, exists_eq_left, Adj]
    omega
  rw [← he]
  ext I
  simp only [mem_inter, mem_sets, subset_inter_iff]
  tauto

/-- The interval recurrence, with no assumption about convergence. -/
theorem Z_rec {m N : ℕ} (hm : 0 < m) (hn : 2*m+1 ≤ N) :
    Z m (range N) =
      (1 + z) * Z m (range (N-2)) + z * Z m (range (N-(2*m+1))) := by
  have h0 : ({0} : Layer) ⊆ range N := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have h1 : ({1} : Layer) ⊆ Ico 1 N := singleton_subset_iff.mpr (mem_Ico.mpr (by omega))
  have e0 : (range N \ nbr m {0}) \ {0} = Ico 2 N \ nbr m {0} := by
    ext b
    simp only [mem_sdiff, mem_range, mem_singleton, mem_Ico, mem_nbr, exists_eq_left, Adj]
    omega
  have e1 : (Ico 1 N \ nbr m {1}) \ {1} = Ico 2 N \ nbr m {1} := by
    ext b
    simp only [mem_sdiff, mem_singleton, mem_Ico, mem_nbr, exists_eq_left, Adj]
    omega
  have e2 : range N \ {0} = Ico 1 N := by
    ext b
    simp only [mem_sdiff, mem_singleton, mem_range, mem_Ico]
    omega
  have e3 : Ico 1 N \ {1} = Ico 2 N := by
    ext b
    simp only [mem_sdiff, mem_singleton, mem_Ico]
    omega
  have hsum : Z m (Ico 2 N) + Z m (Ico (2*m+1) N) =
      Z m (Ico 2 N \ nbr m {0}) + Z m (Ico 2 N \ nbr m {1}) := by
    unfold Z
    rw [← strip_union m N, ← strip_inter hm N, sum_union_inter]
  rw [Z_delete m (range N) 0, e2, Z_delete m (Ico 1 N) 1, e3, M_factor h0 (free_single m 0),
      M_factor h1 (free_single m 1), e0, e1, card_singleton, card_singleton, pow_one,
      ← Z_shift m 2 N, ← Z_shift m (2*m+1) N]
  calc
    _ = Z m (Ico 2 N) + z * (Z m (Ico 2 N \ nbr m {0}) +
      Z m (Ico 2 N \ nbr m {1})) := by ring
    _ = _ := by rw [← hsum]; ring

end Wall
