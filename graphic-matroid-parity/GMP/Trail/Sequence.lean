import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log

/-!
# Finite traces of parent steps

Positions in the list are positive raw names. Zero is a sentinel.
A query will only need the suffixes of its own trace. There are no
conditions on unrelated cycles in an input table.
-/

namespace GMP.Trail

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

def front (l : List ℕ) := l.headD 0

inductive Track (f : ℕ → ℕ) (C : ℕ) : ℕ → List ℕ → Prop where
  | stop (pos : 0 < C) : Track f C 0 []
  | more {i : ℕ} {l : List ℕ} (live : 0 < i) (small : i < C) (rest : Track f C (f i) l) :
      Track f C i (i::l)

namespace Track

theorem start (t : Track f C i l) : front l = i := by cases t <;> rfl

theorem bound (t : Track f C i l) : i < C := by cases t <;> assumption

theorem valid (t : Track f C i l) {x} (e : x ∈ l) : 0 < x ∧ x < C := by
  induction t with
  | stop => simp at e
  | more a b _ ih =>
    rcases List.mem_cons.mp e with rfl|m
    · exact ⟨a,b⟩
    exact ih m

theorem drop (t : Track f C i l) (k : ℕ) : Track f C (front (l.drop k)) (l.drop k) := by
  induction t generalizing k with
  | stop pos => simpa [front] using (stop (f := f) pos)
  | more a b c ih =>
    cases k
    · exact more a b c
    exact ih _

theorem after (t : Track f C i (u ++ v)) : Track f C (front v) v := by
  simpa using t.drop u.length

end Track

/-- The name reached after a jump, the last name skipped if the
    entire jump was possible, and the number of positions skipped. -/
abbrev Jump := ℕ × ℕ × ℕ

def jump (k : ℕ) (l : List ℕ) : Jump :=
  (front (l.drop (2^k)),front (l.drop (2^k-1)),min (2^k) l.length)

def stitch (p q : Jump) : Jump := (q.1,q.2.1,p.2.2+q.2.2)

theorem twice (k : ℕ) (l : List ℕ) :
    stitch (jump k l) (jump k (l.drop (2^k))) = jump (k+1) l := by
  have pos : 0 < 2^k := Nat.two_pow_pos _
  simp only [jump,stitch,List.drop_drop,List.length_drop,Nat.pow_succ,Prod.mk.injEq]
  refine ⟨?_,?_,by omega⟩
  · rw [show 2^k+2^k=2^k*2 by omega]
  rw [show 2^k+(2^k-1)=2^k*2-1 by omega]

@[simp] theorem jump_empty (j : ℕ) : jump j [] = (0,0,0) := by simp [jump,front]

theorem jump_first (f : ℕ → ℕ) (t : Track f C i l) :
    jump 0 l = (if i = 0 then 0 else f i,i,if i = 0 then 0 else 1) := by
  cases t with
  | stop => simp
  | more a b c =>
    simp only [jump,Nat.pow_zero,List.drop_zero,Nat.sub_self,
      List.length_cons,ite_eq_right a.ne']
    exact Prod.ext c.start (Prod.ext rfl (min_eq_left (Nat.succ_pos _)))

end GMP.Trail
