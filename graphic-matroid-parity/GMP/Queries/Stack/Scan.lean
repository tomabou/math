import GMP.Queries.Stack.Budget

/-!
# Applying all thresholds of one state change

The loop reads one channel and one scalar threshold per iteration.
Its proof consumes the prepaid charge associated with the actual
directory of this open interval.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active Threshold)
open Keys (Bit)

abbrev Table := ℕ × Array Threshold
abbrev Cursor (T : Type) := Table × T

def records (x : Table) (n : ℕ) := collect (Generation.read (0,0)) x.2 n

variable {A S Y : Type} {a d b u c n k : ℕ} {E : Bridge.Config}
  {t : Anchor.Test a d A Y} {rate : ℕ → ℕ} {R : Cache (Item A) S} {g : Guide A d}
  {s : Node a d A S} {x : Multiset (Row (Item A))} {p : Handler (Row (Item A)) S}
  {v : Table}

def step {T : Type} (q : T × Threshold → Run T) (i : ℕ) (s : Cursor T) :=
  Cost.bind (Generation.read (0,0) (s.1.2,i)) fun y =>
  frame q (s.1,s.2,y)

def scan {T : Type} (q : T × Threshold → Run T) (s : Cursor T) : Run T :=
  let v := loop s.1.1 (step q) s
  (v.1.2,v.2)

theorem scan_checked {T : Type} {q : T × Threshold → Run T} (a : Checked Bit q) :
    Checked Bit (scan q) := by
  certify_cost [Generation.read_expr (F := Bit) (.pair .index .index) (0,0)]

theorem loop_spec (w : Works (viewTest t) rate) (pos : 0 < E.F) (blank : A)
    (ch : Funded p (Legal (E.capacity a)) R c)
    (debit : Bridge.debit a (rate E.h) c u+9 ≤ b)
    (start : Active E t g b u R s x k) (l : Legal E.M x)
    (fits : Fits g.C g.fuel (records v n)) :
    let y := loop n (step (Anchor.cut blank a d t p)) (v,s)
    y.1.1 = v ∧ ∃ i, Active E t (adjust g (records v n)) b u R y.1.2 x i ∧
      y.2+i ≤ 1+n*(Anchor.cutPrice E.h+4)+k := by
  induction n with
  | zero =>
    have h : records v 0 = 0 := rfl
    rw [h,empty]
    exact ⟨rfl,k,start,by simp [loop,loopFrom]⟩
  | succ n ih =>
    have eq : records v (n+1) = records v n + {(Generation.read (0,0) (v.2,n)).1} :=
      collect_succ _ _ _
    rw [eq] at fits ⊢
    obtain ⟨back,i,ok,time⟩ := ih fits.prior
    obtain ⟨j,act,tm⟩ := ok.cut l w pos blank ch debit fits.spends
      (Generation.read (0,0) (v.2,n)).1.2
    rw [loop_succ,adjust_next]
    simp only [step,back,Cost.bind,frame]
    refine ⟨True.intro,j,act,?_⟩
    have one : (Generation.read (0,0) (v.2,n)).2 = 1 := rfl
    change (Anchor.cut blank a d t p
        ((loop n (step (Anchor.cut blank a d t p)) (v,s)).1.2,
          (Generation.read (0,0) (v.2,n)).1)).2 + j ≤ _ at tm
    rw [Nat.succ_mul]
    omega

end GMP.Queries.Stack
