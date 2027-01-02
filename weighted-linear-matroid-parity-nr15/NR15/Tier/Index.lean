import NR15.Tier.Static

/-!
Indexed compaction with both directions, implemented by a single
scan. A slot can be looked up whenever its original bit was set.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 Finset

abbrev Index := ℕ × Mem ℕ × Mem ℕ
def blank : Index := (0,fun _ => 0,fun _ => 0)

def append (w : Index) (j : ℕ) : Index :=
  (w.1+1,store w.2.1 w.1 j,store w.2.2 j w.1)

def index (v : Mem Bool) (n : ℕ) : Index :=
  NR53.scan blank (fun j w => if v j then append w j else w) n

structure Indexed (v : Mem Bool) (n : ℕ) (w : Index) : Prop where
  lower : ∀ i < w.1, w.2.1 i < n ∧ v (w.2.1 i) = true ∧ w.2.2 (w.2.1 i) = i
  upper : ∀ j < n, v j = true → w.2.2 j < w.1 ∧ w.2.1 (w.2.2 j) = j

variable {v : Mem Bool} {n : ℕ} {w : Index}

theorem indexed (v : Mem Bool) (n : ℕ) : Indexed v n (index v n) := by
  induction n with
  | zero => constructor <;> simp [index,scan,blank]
  | succ n h =>
    let w := index v n
    change Indexed v n w at h
    change Indexed v (n+1) (if v n then append w n else w)
    split
    next yes =>
      constructor
      · intro i hi
        change i < w.1 + 1 at hi
        by_cases e : i = w.1
        · subst i
          simp [append,yes]
        have p : i < w.1 := by omega
        obtain ⟨a,b,c⟩ := h.lower i p
        simp only [append,store_other _ _ e,store_other _ _ a.ne]
        exact ⟨Nat.lt_succ_of_lt a,b,c⟩
      · intro j hj m
        by_cases e : j = n
        · subst j
          simp [append]
        obtain ⟨a,b⟩ := h.upper j (by omega) m
        simp only [append,store_other _ _ e,store_other _ _ a.ne]
        exact ⟨Nat.lt_succ_of_lt a,b⟩
    next no =>
      constructor
      · intro i hi
        obtain ⟨a,b,c⟩ := h.lower i hi
        exact ⟨Nat.lt_succ_of_lt a,b,c⟩
      · intro j hj m
        have e : j ≠ n := fun t => no (t ▸ m)
        exact h.upper j (by omega) m

def mapSlot (h : Indexed v n w) (i : Fin w.1) : Fin n :=
  ⟨w.2.1 i.val,(h.lower _ i.isLt).1⟩

theorem map_inj (h : Indexed v n w) : Function.Injective (mapSlot h) := by
  intro i j e
  exact Fin.ext (((h.lower _ i.isLt).2.2.symm.trans
    (congrArg w.2.2 (congrArg Fin.val e))).trans (h.lower _ j.isLt).2.2)

theorem map_mem (h : Indexed v n w) (i : Fin w.1) : mapSlot h i ∈ ids n v :=
  (mem_ids _ _).mpr (h.lower _ i.isLt).2.1

theorem map_range (h : Indexed v n w) : Set.range (mapSlot h) = (ids n v : Set (Fin n)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact map_mem h i
  · intro j hj
    obtain ⟨a,b⟩ := h.upper j.val j.isLt ((mem_ids _ _).mp hj)
    exact ⟨⟨_,a⟩,Fin.ext b⟩

theorem slot_card (h : Indexed v n w) : w.1 = (ids n v).card := by
  have u : univ.image (mapSlot h) = ids n v := by
    apply coe_injective
    rw [coe_image,coe_univ,Set.image_univ,map_range]
  rw [← u,card_image_of_injective _ (map_inj h),card_univ,Fintype.card_fin]

end NR15.Tier.Stream
