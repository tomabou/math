import GMP.Normalize

/-!
# One verified stable counting pass

A digit is a vertex index. The executable code uses a vector of linked
lists. It initializes each slot, pushes each label once, opens each bucket
once and emits each label once. These are the events counted by the clock.
The filter-based description occurs only in the proof.
-/

namespace GMP.Reduction

/-- A result together with the number of elementary events in its computation. -/
structure Counted (α : Type*) where
  val : α
  clock : ℕ

namespace Radix

variable {α : Type*} {n : ℕ}

/-- Fill the array from right to left. The initial clock counts the slots. -/
def scatter (digit : α → Fin n) : List α → Counted (Vector (List α) n)
  | [] => ⟨Vector.replicate n [],n⟩
  | x :: xs =>
    let t := scatter digit xs
    let i := digit x
    ⟨t.val.set i.val (x :: t.val[i.val]), t.clock + 1⟩

/-- Read one list and attach a previously collected suffix. -/
def emit (suffix : List α) : List α → Counted (List α)
  | [] => ⟨suffix,0⟩
  | x :: xs =>
    let t := emit suffix xs
    ⟨x :: t.val,t.clock+1⟩

def collect (buckets : Vector (List α) n) : List (Fin n) → Counted (List α)
  | [] => ⟨[],0⟩
  | i :: is =>
    let t := collect buckets is
    let a := emit t.val buckets[i.val]
    ⟨a.val,t.clock+a.clock+1⟩

def pass (digit : α → Fin n) (xs : List α) : Counted (List α) :=
  let b := scatter digit xs
  let t := collect b.val (List.finRange n)
  ⟨t.val,b.clock + t.clock⟩

theorem scatter_get (digit : α → Fin n) (xs : List α) (i : Fin n) :
    (scatter digit xs).val[i.val] = xs.filter (fun x => digit x == i) := by
  induction xs with
  | nil => simp [scatter]
  | cons x xs ih =>
    by_cases he : digit x = i
    · simp [scatter,he,ih]
    · have ne : (digit x).val ≠ i.val := fun eq => he (Fin.ext eq)
      simp [scatter,Vector.getElem_set_ne,ne,he,ih]

theorem scatter_clock (digit : α → Fin n) (xs : List α) :
    (scatter digit xs).clock = n + xs.length := by
  induction xs <;> simp [scatter, *,Nat.add_assoc]

theorem emit_eq (suffix xs : List α) :
    emit suffix xs = ⟨xs ++ suffix,xs.length⟩ := by
  induction xs <;> simp [emit, *]

theorem collect_eq (b : Vector (List α) n) (is : List (Fin n)) :
    collect b is = ⟨is.flatMap fun i => b[i.val],
      is.length + (is.flatMap fun i => b[i.val]).length⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [collect,ih,emit_eq,List.flatMap_cons,List.length_cons,List.length_append]
    congr 1
    omega

theorem pass_eq (digit : α → Fin n) (xs : List α) :
    (pass digit xs).val =
      (List.finRange n).flatMap fun i => xs.filter fun x => digit x == i := by
  simp [pass,collect_eq,scatter_get]

private theorem bucket_count [DecidableEq α] (digit : α → Fin n) (xs : List α) (x : α)
    (is : List (Fin n)) (h : is.Nodup) :
    ((is.flatMap fun i => xs.filter fun y => digit y == i).count x) =
      if digit x ∈ is then xs.count x else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.count_append,ih rest]
    by_cases he : digit x = i
    · have hh : (digit x == i) = true := by simp [he]
      rw [List.count_filter (a := x) (p := fun y => digit y == i) hh]
      simp [he,fresh]
    · have hz : (xs.filter (fun y => digit y == i)).count x = 0 :=
        List.count_eq_zero.mpr (by simp [he])
      simp [he,hz]

theorem pass_perm (digit : α → Fin n) (xs : List α) : (pass digit xs).val.Perm xs := by
  classical
  rw [pass_eq,List.perm_iff_count]
  intro x
  rw [bucket_count digit xs x _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange _)]

theorem pass_clock (digit : α → Fin n) (xs : List α) :
    (pass digit xs).clock = 2*(n + xs.length) := by
  have hl := (pass_perm digit xs).length_eq
  simp only [pass,collect_eq,scatter_clock,List.length_finRange] at hl ⊢
  omega

/-- Stability retains any relation already proved within equal digits. -/
theorem pass_order (digit : α → Fin n) {xs : List α} {r : α → α → Prop}
    (h : xs.Pairwise r) :
    (pass digit xs).val.Pairwise fun x y => digit x < digit y ∨ digit x = digit y ∧ r x y := by
  rw [pass_eq,List.pairwise_flatMap]
  constructor
  · intro i _
    apply (h.filter (fun y => digit y == i)).imp_of_mem
    intro a b ha hb hab
    exact Or.inr ⟨(beq_iff_eq.mp (List.mem_filter.mp ha).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm,hab⟩
  · apply (List.pairwise_lt_finRange n).imp
    intro i j lt a ha b hb
    exact Or.inl (by rw [beq_iff_eq.mp (List.mem_filter.mp ha).2,
      beq_iff_eq.mp (List.mem_filter.mp hb).2]; exact lt)

end Radix
end GMP.Reduction
