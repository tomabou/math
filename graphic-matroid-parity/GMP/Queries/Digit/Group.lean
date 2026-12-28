import GMP.Queries.Digit.Walk

/-!
# One ordered group

The construction passes only adjacent differences to the next stage.
The group head is retained. Updating an interior position changes
one old adjacency and at most two new ones.
-/

namespace GMP.Queries.Digit

variable {R : Type}

def adjacent (s : List (Walk R)) : List (Walk R) :=
  List.zipWith join s s.tail

def first : List (Walk R) → List R
  | [] => []
  | w::_ => w.rows

@[simp] theorem adjacent_nil : adjacent ([] : List (Walk R)) = [] := rfl
@[simp] theorem adjacent_one (a : Walk R) : adjacent [a] = [] := rfl
@[simp] theorem adjacent_cons (a b : Walk R) (s : List (Walk R)) :
    adjacent (a::b::s) = join a b :: adjacent (b::s) := rfl

theorem adjacent_size (s : List (Walk R)) : (adjacent s).length = s.length - 1 := by
  simp [adjacent]

theorem adjacent_mem {s : List (Walk R)} {w : Walk R} (hw : w ∈ adjacent s) :
    ∃ a ∈ s, ∃ b ∈ s, w = join a b := by
  induction s with
  | nil => simp at hw
  | cons a s ih =>
    cases s with
    | nil => simp at hw
    | cons b t =>
      rw [adjacent_cons,List.mem_cons] at hw
      rcases hw with eq|he
      · exact ⟨a,by simp,b,by simp,eq⟩
      · obtain ⟨x,hx,y,hy,h⟩ := ih he
        exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,h⟩

theorem first_mem {i : R} {s : List (Walk R)} (h : i ∈ first s) :
    ∃ w ∈ s, i ∈ w.rows := by
  cases s with
  | nil => simp [first] at h
  | cons a s => exact ⟨a,List.mem_cons_self,h⟩

theorem head_bound {s : List (Walk R)} {b : ℕ} (h : ∀ x ∈ s, x.rows.length ≤ b) :
    (first s).length ≤ b := by
  cases s with
  | nil => exact Nat.zero_le _
  | cons a s => exact h a List.mem_cons_self

private theorem propagate (a : R → Bit) (w : Walk R) (s : List (Walk R))
    (head : score a w = 0) (next : ∀ z ∈ adjacent (w::s), score a z = 0) :
    ∀ u ∈ w::s, score a u = 0 := by
  induction s generalizing w with
  | nil => simpa using head
  | cons v s ih =>
    rw [adjacent_cons,List.forall_mem_cons] at next
    have hv := next.1
    rw [score_join,head,zero_add] at hv
    exact List.forall_mem_cons.mpr ⟨head,ih v hv next.2⟩

theorem backwards (a : R → Bit) (s : List (Walk R)) (head : ∀ i ∈ first s, a i = 0)
    (next : ∀ z ∈ adjacent s, score a z = 0) : ∀ u ∈ s, score a u = 0 := by
  cases s with
  | nil => simp
  | cons w s => exact propagate a w s (score_zero a w head) next

/-- The only edge between consecutive sublists. -/
def bridge (l r : List (Walk R)) :=
  match l.getLast?,r.head? with
  | some x,some y => [join x y]
  | _,_ => []

theorem bridge_size (l r : List (Walk R)) : (bridge l r).length ≤ 1 := by
  unfold bridge
  split <;> simp

theorem adjacent_append (l r : List (Walk R)) :
    adjacent (l++r) = adjacent l ++ bridge l r ++ adjacent r := by
  induction l with
  | nil => simp [bridge]
  | cons a l ih =>
    cases l with
    | nil => cases r <;> simp [bridge]
    | cons b l =>
      have eq : bridge (a::b::l) r = bridge (b::l) r := by simp [bridge]
      simp only [List.cons_append] at ih
      simp only [List.cons_append,adjacent_cons,ih,eq]

theorem adjacent_insert (l r : List (Walk R)) (a : Walk R) :
    adjacent (l++a::r) =
      adjacent l ++ (bridge l [a] ++ bridge [a] r) ++ adjacent r := by
  rw [adjacent_append,show bridge l (a::r) = bridge l [a] from rfl,
    show adjacent (a::r) = bridge [a] r ++ adjacent r by cases r <;> rfl]
  simp [List.append_assoc]

end GMP.Queries.Digit
