import GMP.Panels.Accurate

/-!
# Logical view of the descent stack

At depth d the array cell d holds the current pair and all cells above
it still hold their waiting callers. No ancestor is reclassified while
processing a descendant. A failure changes just one level, so the
caller remains a nontrivial request and can immediately retry.
-/

namespace GMP.Panels.Stack

open UMP.Root

abbrev Names := ℕ × ℕ
abbrev Buffer := Array Names

variable {n : ℕ} {B : Board (Fin n)} {u v : Front (Fin n)}
  {s t : Buffer} {x y i j a b : Fin n} {xs : List (Fin n × Fin n)}

/-- A list is recorded from the highest occupied cell downwards. -/
def Stored (s : Buffer) : List (Fin n × Fin n) → Prop
  | [] => True
  | (i,j)::xs => s[xs.length]? = some (i.val,j.val) ∧ Stored s xs

/-- A chain of waiting calls, ending at the current pair i,j. -/
inductive Ladder (B : Board (Fin n)) (u : Front (Fin n)) (s : Buffer) (x y : Fin n) :
    Fin n → Fin n → Prop where
  | start (reach : B.Reach x y) (req : u.Request x y)
      (read : s[B.level x]? = some (x.val,y.val)) : Ladder B u s x y x y
  | descend {i j a b : Fin n} (earlier : Ladder B u s x y i j)
      (cross : Cross (B.A i) (B.A j) a b) (req : u.Request a b)
      (read : s[B.level a]? = some (a.val,b.val)) : Ladder B u s x y a b

namespace Ladder

theorem reach (h : Ladder B u s x y i j) : B.Reach i j := by
  induction h with
  | start prev => exact prev
  | descend _ cross _ _ ih => exact .down ih cross

theorem request (h : Ladder B u s x y i j) : u.Request i j := by
  cases h with
  | start _ req => exact req
  | descend _ _ req => exact req

theorem read (h : Ladder B u s x y i j) :
    s[B.level i]? = some (i.val,j.val) := by
  cases h <;> assumption

theorem depth (h : Ladder B u s x y i j) : B.level i ≤ B.level x := by
  induction h with
  | start => exact le_rfl
  | descend old cross _ _ ih =>
    have step := Board.row_level old.reach.level cross.left
    omega

theorem room (h : Ladder B u s x y i j) : B.level x < s.size := by
  induction h with
  | start _ _ entry => exact (Array.getElem?_eq_some_iff.mp entry).choose
  | descend _ _ _ _ ih => exact ih

theorem root (h : Ladder B u s x y i j) (atTop : B.level i = B.level x) :
    i = x ∧ j = y := by
  cases h with
  | start => exact ⟨rfl,rfl⟩
  | descend old cross =>
    have step := Board.row_level old.reach.level cross.left
    have bound := old.depth
    omega

theorem resume (h : Ladder B u s x y i j) (below : B.level i ≠ B.level x) :
    ∃ p q, B.level p = B.level i + 1 ∧ Ladder B u s x y p q := by
  cases h with
  | start => contradiction
  | descend old cross => exact ⟨_,_,Board.row_level old.reach.level cross.left,old⟩

theorem transfer (h : Ladder B u s x y i j)
    (read : ∀ d, B.level i ≤ d → t[d]? = s[d]?)
    (req : ∀ a b, B.level i ≤ B.level a → B.level a = B.level b →
      u.Request a b → v.Request a b) : Ladder B v t x y i j := by
  induction h with
  | start reach ok val =>
    exact .start reach (req _ _ le_rfl reach.level ok) ((read _ le_rfl).trans val)
  | descend old cross ok val ih =>
    have l := Board.row_level old.reach.level cross.left
    have r := Board.row_level old.reach.level cross.flip.left
    have le := Nat.le_of_lt (Nat.lt_of_succ_le (l.ge))
    exact .descend (ih (fun d e => read _ (le.trans e))
      (fun a b e => req a b (le.trans e))) cross
      (req _ _ le_rfl (Nat.succ.inj (l.symm.trans r)) ok) ((read _ le_rfl).trans val)

theorem push (h : Ladder B u s x y i j)
    (g : Cross (B.A i) (B.A j) a b) (req : u.Request a b) :
    Ladder B u (s.setIfInBounds (B.level i - 1) (a.val,b.val)) x y a b := by
  have step := Board.row_level h.reach.level g.left
  have bound := h.depth.trans_lt h.room
  rw [step,Nat.add_sub_cancel]
  refine .descend (h.transfer ?_ (fun _ _ _ _ z => z)) g req ?_
  · intro d ge
    simp [show B.level a ≠ d by omega]
  · simp [show B.level a < s.size by omega]

theorem pop (h : Ladder B u s x y i j) (below : B.level i ≠ B.level x)
    (bad : B.Failed u v i j) :
    ∃ p q, B.level p = B.level i + 1 ∧ Ladder B v s x y p q := by
  obtain ⟨p,q,eq,old⟩ := h.resume below
  refine ⟨p,q,eq,old.transfer (fun _ _ => rfl) ?_⟩
  intro a b ge e
  exact bad.change.request (by omega) (by omega)

/-- A successful descent has already written every cell needed for
realization. No copying or unwinding traversal is necessary. -/
theorem stored (h : Ladder B u s x y i j)
    (r : B.Route i j xs) (record : Stored s xs) :
    ∃ ys, B.Route x y ys ∧ Stored s ((x,y)::ys) := by
  induction h generalizing xs with
  | start _ _ val =>
    rw [r.length.1] at val
    exact ⟨xs,r,val,record⟩
  | descend _ g _ val ih =>
    rw [r.length.1] at val
    exact ih (.up g r) ⟨val,record⟩

end Ladder
end GMP.Panels.Stack
