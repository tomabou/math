import Rank2.Forest.Compiler

/-! Padding by the identity permits two endpoint lists of different sizes.
Both are placed in the exact chart format of the merge operation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Merge
variable {α K : Type} [Field K] {x : α → K} {l : List (Test α)} {u : ℕ}

def Test.single (a : Sum α) : Test α := ⟨[a],[0],false⟩

@[simp] theorem Test.value_single (a : Sum α) :
    (Test.single a).value x = a.value x := by simp [single,value,score]

@[simp] theorem Test.weight_single (a : Sum α) :
    (Test.single a).weight = a.weight + 5 := by
  simp [single,weight,size]
  omega

def Clear (x : α → K) (l : List (Test α)) :=
  ∀ a ∈ l, a.value x ≠ 0

@[simp] theorem clear_nil : Clear x [] := by simp [Clear]

@[simp] theorem clear_cons {t : Test α} : Clear x (t::l) ↔ t.value x ≠ 0 ∧ Clear x l := by
  simp [Clear]

@[simp] theorem clear_append {r : List (Test α)} :
    Clear x (l++r) ↔ Clear x l ∧ Clear x r := by
  simp [Clear]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha),fun a ha => h a (.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

theorem total_nonzero : total x l ≠ 0 ↔ Clear x l := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    rw [clear_cons,← ih]
    simp [total]

def pad (l : List (Step α)) (u : ℕ) :=
  l ++ List.replicate (u-l.length) .nop

def schedule (l : List (Step α)) (u : ℕ) (i : Fin u) : Step α :=
  (pad l u).get ⟨i,by rw [pad,List.length_append,List.length_replicate]; omega⟩

def slot (l : List (Test α)) (u : ℕ) (i : Slot u 3) : Atom α :=
  (schedule (compile l) u i.1).matrix i.2.1 i.2.2

theorem schedule_eq {a : List (Step α)} (h : a.length ≤ u) :
    (List.finRange u).map (schedule a u) = pad a u := by
  have he : (pad a u).length = u := by simp [pad,h]
  rw [← List.ofFn_eq_map]
  exact (List.ofFn_congr he (pad a u).get).symm.trans (List.ofFn_get _)

theorem nop_value (x : α → K) : Step.value x .nop = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Step.value,Step.matrix,Atom.value,Matrix.one_apply]

theorem ordered_eq (x : α → K) (h : weight l ≤ u) :
    ordered (fun i => Atom.value x (slot l u i)) =
      ((compile l).map (Step.value x)).prod := by
  have he : (compile l).length ≤ u := (length l).le.trans h
  change ((List.finRange u).map
    (fun i => Step.value x (schedule (compile l) u i))).prod = _
  rw [← Function.comp_def,← List.map_map,schedule_eq he]
  simp [pad,nop_value]

theorem nonzero_iff (x : α → K) (h : weight l ≤ u) :
    Nonzero (fun i => Atom.value x (slot l u i)) ↔ Clear x l := by
  rw [Nonzero,ordered_eq x h,product_at_zero,total_nonzero]

end Rank2.Forest.Circuit
