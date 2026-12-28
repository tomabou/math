import GMP.Near.Prefix.Progress

/-!
# Classifying a child answer

With a first witness already held, a second witness of any
different color suffices. If a child already supplies a pair,
one can return that pair without any further comparison.
-/

namespace GMP.Near.Prefix

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {E : Type}

abbrev Response (E : Type) := E × Phase × Pair

def same (b : Backend E) (v : E × ℕ × ℕ) := (b.same v).1

def choose (b : Backend E) (z : Response E) : Output :=
  let c := z.2.1.1
  let u := z.2.1.2.1
  let p := z.2.2
  if p.2 = 0 then
    if u = 0 then
      if p.1 = 0 then next (discard c) 0 else next (settle c) p.1
    else
      if p.1 = 0 then next (extend c) u
      else if same b (z.1,u,p.1) then next (extend c) u else done c (u,p.1)
  else done c p

def target (p : Phase) := if p.2.1 = 0 then p.1.1 else p.1.2.1

def sameFormula (b : Backend E) : Formula Bit (same b) := Formula.lift b.checkedSame

def chooseFormula (b : Backend E) : Formula Bit (choose b) := by
  fixed_formula [sameFormula b]

def targetFormula : Formula Bit target := by fixed_formula

variable {W : World E} {b : Backend E} {C : ℕ} {e : E} {v : Span}
  {c : Cursor} {u d : ℕ} {p : Pair}

theorem choose_left (b : Backend E) (e : E) (s : Saved W v c) (lt : c.1 < v.2)
    (h : Describes W.color (W.member c.1) p) :
    Progress W v c 0 (choose b (e,(c,0,d),p)) := by
  cases h with
  | empty none => exact s.skip lt none
  | mono m all =>
    simp only [choose,ite_true,Nat.succ_ne_zero,ite_false]
    exact s.keep lt m all
  | two m n diff =>
    simp only [choose,Nat.succ_ne_zero,ite_false]
    exact s.done (.two (s.either lt m) (s.either lt n) diff)

theorem choose_right (laws : Laws b W C) (ok : W.valid e) (s : Saved W v c)
    (m : W.In v.1 c.2.1 u) (lt : c.2.1 < v.2)
    (h : Describes W.color (W.member c.2.1) p) :
    Progress W v c (u+1) (choose b (e,(c,u+1,d),p)) := by
  cases h with
  | empty none =>
    simp only [choose,ite_true,Nat.succ_ne_zero,ite_false]
    exact s.agree lt m (fun i h => (none i h).elim)
  | @mono j n all =>
    simp only [choose,ite_true,Nat.succ_ne_zero,ite_false]
    have eq := laws.same _ ok u j (m.known (s.right.trans s.bounded))
      ⟨_,lt.trans_le s.bounded,n⟩
    by_cases h : same b (e,u+1,j+1) = true
    · rw [ite_eq_left h]
      exact s.agree lt m (fun i hi => (all i hi).trans (eq.mp h).symm)
    rw [ite_eq_right h]
    exact s.done (.two (m.extend s.right) (s.other lt n) (mt eq.mpr h))
  | two x y diff =>
    simp only [choose,Nat.succ_ne_zero,ite_false]
    exact s.done (.two (s.other lt x) (s.other lt y) diff)

theorem choose_ok (laws : Laws b W C) (ok : W.valid e) (q : Phase)
    (s : Saved W v q.1) (held : Holding W v q.1 q.2.1) (ne : target q ≠ q.1.2.2)
    (h : Describes W.color (W.member (target q)) p) :
    Progress W v q.1 q.2.1 (choose b (e,q,p)) := by
  obtain ⟨c,u,d⟩ := q
  have lim : c.2.2 = v.2 := s.limit
  have right : c.2.1 ≤ v.2 := s.right
  have mid : c.1 ≤ c.2.1 := s.middle
  cases u with
  | zero =>
    simp only [target,ite_true] at ne h
    exact choose_left (c := c) _ _ s (by omega) h
  | succ u =>
    simp only [target,Nat.succ_ne_zero,ite_false] at ne h
    exact choose_right (c := c) laws ok s (held _ rfl) (by omega) h

end GMP.Near.Prefix
