import Rank2.Forest.Blend
import Rank2.Forest.Seal

/-! Static supports and weight accounting for balanced merges. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest

variable {m : ℕ} {A B D : Support m}

theorem Inside.refl (B : Support m) : Inside B B := fun _ h => h

theorem Inside.trans (ha : Inside A B) (hb : Inside B D) : Inside A D :=
  fun i hi => hb i (ha i hi)

theorem Inside.count_le (ha : Inside A B) : count A ≤ count B := Circuit.Seal.size_mono ha

def blank (m : ℕ) : Support m := fun _ => false

def joint (A B : Support m) : Support m := fun i => A i || B i

@[simp] theorem blank_count (m : ℕ) : count (blank m) = 0 := by simp [count,blank]

theorem blank_inside (A : Support m) : Inside (blank m) A := by simp [Inside,blank]

@[simp] theorem joint_apply (A B : Support m) (i : Fin m) :
    joint A B i = true ↔ A i = true ∨ B i = true := by simp [joint]

theorem joint_left (A B : Support m) : Inside A (joint A B) :=
  fun _ hi => (joint_apply ..).mpr (.inl hi)

theorem joint_right (A B : Support m) : Inside B (joint A B) :=
  fun _ hi => (joint_apply ..).mpr (.inr hi)

theorem joint_inside (ha : Inside A D) (hb : Inside B D) : Inside (joint A B) D :=
  fun i hi => (joint_apply ..).mp hi |>.elim (ha i) (hb i)

theorem joint_count (A B : Support m) : count (joint A B) ≤ count A + count B := by
  have he : (Finset.univ.filter fun i => joint A B i) =
      (Finset.univ.filter fun i => A i) ∪ (Finset.univ.filter fun i => B i) := by
    ext i
    simp
  unfold count
  rw [he]
  exact Finset.card_union_le ..

@[simp] theorem joint_blank (A : Support m) : joint A (blank m) = A := by
  ext i
  simp [joint,blank]

@[simp] theorem blank_joint (A : Support m) : joint (blank m) A = A := by
  ext i
  simp [joint,blank]

theorem joint_assoc (A B D : Support m) : joint (joint A B) D = joint A (joint B D) := by
  ext i
  simp [joint,Bool.or_assoc]

variable {I : Type*}

def areas (f : I → Support m) (l : List I) : Support m :=
  fun i => l.any fun j => f j i

@[simp] theorem areas_iff {f : I → Support m} {l : List I} {i : Fin m} :
    areas f l i = true ↔ ∃ j ∈ l, f j i = true := by simp [areas]

theorem area_in {f : I → Support m} {l : List I} {j : I} (hj : j ∈ l) : Inside (f j) (areas f l) :=
  fun _ hi => areas_iff.mpr ⟨j,hj,hi⟩

theorem areas_mono {f : I → Support m} {l r : List I} (h : l ⊆ r) :
    Inside (areas f l) (areas f r) := by
  intro i hi
  obtain ⟨j,hj,hj'⟩ := areas_iff.mp hi
  exact areas_iff.mpr ⟨j,h hj,hj'⟩

@[simp] theorem areas_nil (f : I → Support m) : areas f [] = blank m := rfl

@[simp] theorem areas_cons (f : I → Support m) (j : I) (l : List I) :
    areas f (j :: l) = joint (f j) (areas f l) := rfl

@[simp] theorem areas_append (f : I → Support m) (l r : List I) :
    areas f (l++r) = joint (areas f l) (areas f r) := by
  ext i
  simp [areas,joint]

theorem areas_count (f : I → Support m) (l : List I) :
    count (areas f l) ≤ (l.map (fun j => count (f j))).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [areas_cons,List.map_cons,List.sum_cons]
    exact (joint_count ..).trans (Nat.add_le_add_left ih _)

theorem areas_bound (f : I → Support m) {l : List I} {n : ℕ}
    (h : ∀ j ∈ l, count (f j) ≤ n) : count (areas f l) ≤ n*l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [areas_cons,List.length_cons,Nat.mul_succ,add_comm _ n]
    exact (joint_count ..).trans (Nat.add_le_add (h j (by simp))
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem pair_count (i j : Fin m) : count (Internal.pairMask i j) ≤ 2 := by
  unfold count
  refine (Finset.card_le_card (t := {i,j}) ?_).trans ?_
  · intro k hk
    simpa [Internal.pairMask] using hk
  · have h := Finset.card_insert_le i ({j} : Finset (Fin m))
    rw [Finset.card_singleton] at h
    exact h

end Rank2.Forest
