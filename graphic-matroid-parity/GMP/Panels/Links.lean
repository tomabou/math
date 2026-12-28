import GMP.Panels.Front
import GMP.Structures.Auto
import GMP.Time.Checked

/-!
# Checked member-list operations for known colors

Every row has a pending bit, a class name and a next pointer. The
length in the class header controls traversal. A merger moves all
members of the smaller class, including erased members, to the front
of the larger list. Historical sizes can therefore be used throughout.
-/

namespace GMP.Panels.Colors

open GMP.Cost

abbrev Entry := Bool × ℕ × ℕ
abbrev Header := ℕ × ℕ
abbrev Store := Array Entry × Array Header

/-- Remaining source, current destination, destination color, row storage. -/
abbrev Cursor := (ℕ × ℕ × ℕ) × Array Entry

def move (s : Cursor) : Run Cursor :=
  Cost.bind (read s.2 s.1.1 (false,0,0)) fun a =>
  edit ((a.2.2,s.1.1,s.1.2.2),s.2) s.1.1 (a.1,s.1.2.2,s.1.2.1)

def migrate (n : ℕ) (s : Cursor) : Run Cursor :=
  loop n (fun _ => move) s

theorem move_checked : Checked Bit move := by
  unfold move
  certify_cost

theorem move_cost (s : Cursor) : (move s).2 = 3 := by rfl

theorem migrate_cost (n : ℕ) (s : Cursor) : (migrate n s).2 = 1 + 5*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold migrate at *
    rw [loop_succ]
    dsimp only
    rw [ih,move_cost]
    omega

variable {n : ℕ} {A B : Array Entry} {f g : Fin n → Bool} {c d : Fin n}
  {x y : ℕ} {xs ys : List (Fin n)}

/-- The final pointer is immaterial and need not be a valid cell. -/
inductive Linked (A : Array Entry) (f : Fin n → Bool) (c : Fin n) :
    ℕ → List (Fin n) → Prop where
  | nil (x : ℕ) : Linked A f c x []
  | cons {i : Fin n} {x : ℕ} {xs : List (Fin n)}
      (first : A[i.val]? = some (f i,c.val,x)) (tail : Linked A f c x xs) :
      Linked A f c i.val (i::xs)

theorem Linked.transfer (h : Linked A f c x xs)
    (same : ∀ i ∈ xs, ∀ y, A[i.val]? = some (f i,c.val,y) →
      B[i.val]? = some (g i,c.val,y)) : Linked B g c x xs := by
  induction h with
  | nil => exact .nil _
  | cons first _ ih =>
    exact .cons (same _ List.mem_cons_self _ first)
      (ih (fun i hi => same i (List.mem_cons_of_mem _ hi)))

theorem Linked.untouched (h : Linked A f c x xs) (eq : ∀ i ∈ xs, B[i.val]? = A[i.val]?) :
    Linked B f c x xs :=
  h.transfer (fun i hi _ e => (eq i hi).trans e)

theorem Linked.find (h : Linked A f c x xs) {i : Fin n} (hi : i ∈ xs) :
    ∃ j, A[i.val]? = some (f i,c.val,j) := by
  induction h with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨_,first⟩
    · exact ih hi

theorem move_eq {i : Fin n} (h : A[i.val]? = some (f i,c.val,x)) :
    (move ((i.val,y,d.val),A)).1 =
    ((x,i.val,d.val),A.setIfInBounds i.val (f i,d.val,y)) := by
  simp [move,Cost.bind,Cost.read,h,edit,write]


theorem migrate_correct (src : Linked A f c x xs) (dst : Linked A f d y ys)
    (nd : xs.Nodup) (sep : xs.Disjoint ys) (start : ℕ) :
    let z := (loopFrom (fun _ => move) xs.length start ((x,y,d.val),A)).1
    Linked z.2 f d z.1.2.1 (xs.reverse ++ ys) ∧
    (∀ i : Fin n, i ∉ xs → z.2[i.val]? = A[i.val]?) := by
  induction xs generalizing A x y ys start with
  | nil => exact ⟨dst,fun _ _ => rfl⟩
  | cons i xs ih =>
    cases src
    rename_i x head tail
    have bound := (Array.getElem?_eq_some_iff.mp head).choose
    have fresh := (List.nodup_cons.mp nd).1
    have disc := List.disjoint_left.mp sep List.mem_cons_self
    let a := A.setIfInBounds i.val (f i,d.val,y)
    have keep (j : Fin n) (ne : j ≠ i) : a[j.val]? = A[j.val]? := by
      unfold a
      rw [Array.getElem?_setIfInBounds]
      exact ite_eq_right (fun eq => ne (Fin.ext eq.symm))
    have next : Linked a f c x xs :=
      tail.untouched (fun j hj => keep _ (fun eq => fresh (eq ▸ hj)))
    have out : Linked a f d i.val (i::ys) := by
      refine .cons ?_ (dst.untouched (fun j hj => keep _ (fun eq => disc (eq ▸ hj))))
      simp [a,bound]
    have dis : xs.Disjoint (i::ys) := by
      rw [List.disjoint_left]
      intro j hj bad
      rcases List.mem_cons.mp bad with eq|hy
      · exact fresh (eq ▸ hj)
      · exact List.disjoint_left.mp sep (List.mem_cons_of_mem _ hj) hy
    rw [List.length_cons,loopFrom,move_eq head]
    have result := ih next out (List.nodup_cons.mp nd).2 dis (start+1)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨result.1,fun j hj =>
      (result.2 j (fun hm => hj (List.mem_cons_of_mem _ hm))).trans
        (keep _ (fun eq => hj (List.mem_cons.mpr (.inl eq))))⟩

end GMP.Panels.Colors
