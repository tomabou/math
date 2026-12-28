import GMP.Time.Search.CutPass

/-!
# Reading the processed ancestors

Two scalar reads suffice for both endpoints of a positive chain,
even if the path between them has many zero gaps.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI

variable {n m k i j a : ℕ} {x : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)} {u : Token (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo}

structure Frame (f : Family (Node n m)) (c : Config (Node n m))
    (t : State (Node n m) Bit) (k : ℕ) (p : Tags.Table) (q : Book) : Prop where
  tags : Tags.Stores p c t
  book : Book.Holds q t f
  date : f.Dated c t k

structure Written (b : Memo) (f : Family (Node n m)) (k i : ℕ) : Prop where
  size : b.size = 2*Tree.capacity n m
  zero : memo b 0 = (0,0)
  known : ∀ j < f.size, i ≤ j → memo b (Tree.capacity n m+j) = f.climb k j

theorem Frame.due (h : Frame f c t k p q) (hi : i < f.size) :
    deadline q k (Tree.capacity n m+i) = f.limit k i := by
  have e := h.book.stores.parents (.wall i) hi
  rw [slot_wall] at e
  rw [deadline,e,Family.limit]
  cases a : f.parent (.wall i) with
  | none => rfl
  | some j =>
    have hj := (h.book.sound.below (.wall i) hi _ a).1
    have nz : Tree.capacity n m+j ≠ 0 := ne_of_gt (Nat.add_pos_left (N_pos _ _) _)
    simp only [wallId,Option.map_some,Option.getD_some,ite_eq_right nz,
      h.book.stores.heads _ hj,header]

theorem Written.at_parent (w : Written b f k a) (h : Frame f c t k p q) (on : f.active u)
    (processed : ∀ j, f.parent u = some j → a ≤ j) :
    memo b (q.link (slot u)) = f.cursor k u := by
  rw [h.book.stores.parents _ on]
  cases e : f.parent u with
  | none =>
    rw [Family.cursor_blank (h.date.no_chain on e)]
    exact w.zero
  | some j =>
    have hj := (h.date.below _ on _ e).1
    rw [h.date.lift_cursor on e]
    exact w.known _ hj (processed j e)

def cutRow (f : Family (Node n m)) (c : Config (Node n m))
    (t : State (Node n m) Bit) (k i : ℕ) : Row :=
  (0,num (f.row i).tip,c.height t (f.row i).tip,num (f.row i).bud,(f.cursor k (.wall i)).1)

def entry (f : Family (Node n m)) (c : Config (Node n m))
    (t : State (Node n m) Bit) (k i : ℕ) : Update :=
  (f.climb k i,if f.keep k i then (f.cid k i,cutRow f c t k i) else (0,Row.blank))

theorem Frame.inspect (h : Frame f c t k p q) (hi : i < f.size) (w : Written b f k (i+1)) :
    let z := Frozen.inspect (Tree.capacity n m+i,(k,p,q),b)
    z.1 = entry f c t k i ∧ z.2 ≤ 17 := by
  have parent := w.at_parent (u := .wall i) h hi (fun _ e => h.date.later hi e)
  rw [slot_wall] at parent
  rw [inspect_eq,h.due hi,h.book.stores.heads _ hi,parent,header,h.tags.reads,
    Tags.data_height (h.date.labeled hi)]
  dsimp only
  refine ⟨?_,by split <;> omega⟩
  unfold entry message Family.climb cutRow Family.cid
  simp only [← Family.cursor_outer]
  by_cases hgap : (f.row i).round < f.limit k i
  · have kept : f.keep k i := ⟨hi,hgap⟩
    simp only [ite_eq_left kept,ite_eq_left hgap]
  have off : ¬ f.keep k i := fun e => hgap e.2
  simp only [ite_eq_right off,ite_eq_right hgap]

theorem Frame.step (h : Frame f c t k p q) (hi : i < f.size) (w : Written b f k (i+1))
    (e : f.size = i + (a+1)) (d : Table) :
    let z := Frozen.step (a,(k,p,q),b,d)
    let j := Tree.capacity n m+i
    let y := entry f c t k i
    z.1 = ((k,p,q),b.setIfInBounds j y.1,d.setIfInBounds y.2.1 y.2.2) ∧ z.2 ≤ 28 := by
  obtain ⟨eq,price⟩ := h.inspect hi w
  have dec : q.count - (a+1) = i := by rw [h.book.stores.length,e]; omega
  simp only [Frozen.step,Cost.bind,Cost.add,Cost.sub,dec,h.book.stores.dimension,install_eq,
    eq,true_and]
  omega

end GMP.Search.Frozen
