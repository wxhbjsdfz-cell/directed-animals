import Wall.Layers

/-!
# Finite independent sets

This is a formal-series version of the hard-particle method. No probability
measure or convergence theorem is used. The independent sets in this file
are auxiliary objects, not the animals themselves.
-/
open Finset PowerSeries
namespace Wall

def Free (m : ℕ) (I : Layer) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ¬ Adj m a b

instance (m : ℕ) (I : Layer) : Decidable (Free m I) := by
  unfold Free
  infer_instance

theorem free_mono {m : ℕ} {I J : Layer} (h : Free m I) (hs : J ⊆ I) :
    Free m J := fun a ha b hb => h a (hs ha) b (hs hb)

theorem free_flat (m : ℕ) {S : Layer} (h : Flat S) : Free m S :=
  fun a ha b hb hadj => hadj.1 (h a ha b hb)

theorem free_single (m a : ℕ) : Free m {a} := by
  simp [Free, Adj]

def sets (m : ℕ) (W : Layer) : Finset Layer := W.powerset.filter (Free m)

@[simp] theorem mem_sets {m : ℕ} {W I : Layer} :
    I ∈ sets m W ↔ I ⊆ W ∧ Free m I := by
  simp [sets]

/-- Formal activity of the hard particles. -/
noncomputable def z : Series := (1 + X : Series)⁻¹ - 1

theorem z_const : constantCoeff z = 0 := by
  simp [z, PowerSeries.constantCoeff_inv]

theorem z_id : (1 + X) * (1 + z) = 1 := by
  rw [z, add_sub_cancel]
  exact PowerSeries.mul_inv_cancel _ (by simp)

theorem z_neg : -z = X * (1 + z) := by
  calc
    -z = X * (1 + z) + (1 - (1 + X) * (1 + z)) := by ring
    _ = X * (1 + z) := by rw [z_id]; ring

noncomputable def Z (m : ℕ) (W : Layer) : Series :=
  ∑ I ∈ sets m W, z ^ I.card

noncomputable def M (m : ℕ) (W S : Layer) : Series :=
  ∑ I ∈ sets m W with S ⊆ I, z ^ I.card

@[simp] theorem M_empty (m : ℕ) (W : Layer) : M m W ∅ = Z m W := by
  simp [M, Z]

theorem Z_const (m : ℕ) (W : Layer) : constantCoeff (Z m W) = 1 := by
  rw [Z, map_sum, sum_eq_single_of_mem ∅ (by simp [Free])]
  · simp
  · intro I _ hi
    rw [map_pow, z_const, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hi))]

/-- Fix an independent set of occupied sites and delete its closed neighborhood. -/
theorem M_factor {m : ℕ} {W S : Layer} (h : S ⊆ W) (hf : Free m S) :
    M m W S = z ^ S.card * Z m ((W \ nbr m S) \ S) := by
  rw [M, Z, mul_sum]
  symm
  have dis : ∀ I ∈ sets m ((W \ nbr m S) \ S), Disjoint I S := by
    intro I hi
    exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp ((mem_sets.mp hi).1 hx)).2
  apply sum_bij (fun I _ => I ∪ S)
  · intro I hi
    obtain ⟨hiw, hif⟩ := mem_sets.mp hi
    refine mem_filter.mpr ⟨mem_sets.mpr ⟨?_, ?_⟩, subset_union_right⟩
    · intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact (mem_sdiff.mp (mem_sdiff.mp (hiw ha)).1).1
      · exact h ha
    · intro a ha b hb hab
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hif a ha b hb hab
      · exact (mem_sdiff.mp (mem_sdiff.mp (hiw ha)).1).2
          (mem_nbr.mpr ⟨b, hb, adj_swap hab⟩)
      · exact (mem_sdiff.mp (mem_sdiff.mp (hiw hb)).1).2
          (mem_nbr.mpr ⟨a, ha, hab⟩)
      · exact hf a ha b hb hab
  · intro I hi J hj he
    have he' := congrArg (fun K : Layer => K \ S) he
    simpa only [union_sdiff_cancel_right (dis I hi), union_sdiff_cancel_right (dis J hj)] using he'
  · intro J hj
    obtain ⟨hj, hsj⟩ := mem_filter.mp hj
    obtain ⟨hjw, hjf⟩ := mem_sets.mp hj
    refine ⟨J \ S, mem_sets.mpr ⟨?_, free_mono hjf sdiff_subset⟩, sdiff_union_of_subset hsj⟩
    intro a ha
    obtain ⟨haj, has⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hjw haj, ?_⟩, has⟩
    intro hb
    obtain ⟨b, hbs, hba⟩ := mem_nbr.mp hb
    exact hjf b (hsj hbs) a haj hba
  · intro I hi
    rw [card_union_of_disjoint (dis I hi), pow_add, mul_comm]

theorem alternating (U : Layer) :
    (∑ T ∈ U.powerset, (-1 : Series)^T.card) = if U = ∅ then 1 else 0 := by
  have h := Finset.prod_one_add (f := fun _ : ℕ => (-1 : Series)) U
  simp only [add_neg_cancel, prod_const] at h
  rw [← h]
  by_cases hu : U = ∅
  · simp [hu]
  · rw [if_neg hu, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hu))]

/-- Inclusion-exclusion for an arbitrary set of forbidden sites. -/
theorem avoid (m : ℕ) (W U : Layer) :
    (∑ T ∈ U.powerset, (-1 : Series)^T.card * M m W T) = Z m (W \ U) := by
  have hh : sets m (W \ U) = (sets m W).filter (fun I => U ∩ I = ∅) := by
    ext I
    simp only [mem_filter, mem_sets, ← disjoint_iff_inter_eq_empty, disjoint_left]
    constructor
    · rintro ⟨h, hf⟩
      exact ⟨⟨fun _ hx => (mem_sdiff.mp (h hx)).1, hf⟩,
        fun _ hu hx => (mem_sdiff.mp (h hx)).2 hu⟩
    · rintro ⟨⟨h, hf⟩, h'⟩
      exact ⟨fun _ hx => mem_sdiff.mpr ⟨h hx, fun hu => h' hu hx⟩, hf⟩
  simp only [M, Z, hh, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro I _
  rw [← sum_filter, ← sum_mul]
  have hfilter : U.powerset.filter (· ⊆ I) = (U ∩ I).powerset := by
    ext T
    simp [subset_inter_iff]
  rw [hfilter, alternating]
  split <;> simp

theorem Z_delete (m : ℕ) (W : Layer) (a : ℕ) :
    Z m W = Z m (W \ {a}) + M m W {a} := by
  have h := avoid m W {a}
  rw [show ({a} : Layer).powerset = {∅, {a}} by
        change (insert a (∅ : Layer)).powerset = _
        rw [powerset_insert]; simp] at h
  simp at h
  rw [← sub_eq_add_neg] at h
  exact sub_eq_iff_eq_add.mp h

/-- Each isolated vertex contributes a factor of 1 + z. -/
theorem Z_split {m : ℕ} {W S : Layer} (h : S ⊆ W)
    (hi : ∀ a ∈ S, ∀ b ∈ W, ¬ Adj m a b) :
    Z m W = (1 + z) ^ S.card * Z m (W \ S) := by
  induction S using Finset.induction_on generalizing W with
  | empty => simp
  | @insert a S ha ih =>
    have hx : ({a} : Layer) ⊆ W := singleton_subset_iff.mpr (h (mem_insert_self ..))
    have he : W \ nbr m {a} = W := by
      ext b
      simp only [mem_sdiff, mem_nbr, mem_singleton, exists_eq_left,
        and_iff_left_iff_imp]
      exact hi a (mem_insert_self ..) b
    have hs : S ⊆ W \ {a} := by
      intro b hb
      exact mem_sdiff.mpr ⟨h (mem_insert_of_mem hb), fun ht =>
        ha ((mem_singleton.mp ht) ▸ hb)⟩
    have h' := ih hs (fun b hb c hc =>
      hi b (mem_insert_of_mem hb) c (mem_sdiff.mp hc).1)
    have hdiff : (W \ {a}) \ S = W \ insert a S := by
      ext b
      simp [and_assoc]
    rw [Z_delete m W a, M_factor hx (free_single m a), he, card_singleton,
      pow_one, h', hdiff, card_insert_of_notMem ha, pow_succ]
    ring

/-- Unnormalised signed gas moments satisfy the exact animal recurrence. -/
theorem gas_rec {m : ℕ} {W S : Layer} (h : S ⊆ W) (hf : Free m S) :
    (-1 : Series)^S.card * M m W S =
      X ^ S.card * ∑ T ∈ (nbr m S).powerset, (-1 : Series)^T.card * M m W T := by
  have hs : S ⊆ W \ nbr m S := by
    intro a ha
    refine mem_sdiff.mpr ⟨h ha, ?_⟩
    intro hb
    obtain ⟨b, hbs, hba⟩ := mem_nbr.mp hb
    exact hf b hbs a ha hba
  have hi : ∀ a ∈ S, ∀ b ∈ W \ nbr m S, ¬ Adj m a b :=
    fun a ha b hb hab => (mem_sdiff.mp hb).2 (mem_nbr.mpr ⟨a, ha, hab⟩)
  rw [avoid, M_factor h hf, Z_split hs hi, ← mul_assoc, ← mul_pow, neg_one_mul,
    z_neg, mul_pow, mul_assoc]

end Wall
