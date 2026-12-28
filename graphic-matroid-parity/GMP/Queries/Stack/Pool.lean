import GMP.Queries.Stack.Base

/-!
# Lifting operations through the input pool
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Keys (Bit)

variable {X S Z Y : Type} {M c : ℕ} {z z' : Z} {P : X → Prop}
  {R Q : Cache X S} {p : Move S Z} {f : Fee} {w : Action X S Z}
  {query : Net.Machine S Z X Y} {y : Y} {v : X → Bit}

def both (w : Action X S Z) : Action X (Cell X S) Z :=
  fun s =>
    let r := Pool.both w ((s.1.1.1,s.1.1.2,s.1.2),s.2)
    (((r.1.1,r.1.2.1),r.1.2.2),r.2)

theorem both_checked (a : Scalar Bit X) (h : Checked Bit w) :
    Checked Bit (both w) := by certify_cost [Pool.both_checked a h]

theorem both_spec (a : Funded w (Legal M) (held z R) c) :
    Funded (both w) (Legal M) (held z (Pool.Buffered M R)) (c+22) := by
  refine ⟨a.smaller,?_⟩
  rintro ⟨⟨v,s⟩,z⟩ x y cmd i ⟨e,ok,h⟩ l r op
  obtain ⟨k,⟨pool,eq,g⟩,t⟩ := (Pool.both_spec (fun q => q) a).change
    (s := (v,s,z)) ⟨ok,e,h⟩ l r op
  exact ⟨k,⟨eq,pool,g⟩,t⟩

def keep (X : Type) (p : Move S Z) : Move (Cell X S) Z :=
  fun s =>
    let r := frame p (s.1.1,s.1.2,s.2)
    (((r.1.1,r.1.2.1),r.1.2.2),r.2)

theorem keep_checked (X : Type) (h : Checked Bit p) :
    Checked Bit (keep X p) := by certify_cost

theorem Transition.keep (a : Transition p M z z' P R Q f) :
    Transition (Stack.keep X p) M z z' P (Pool.Buffered M R) (Pool.Buffered M Q) f := by
  rintro ⟨s,t⟩ x k ⟨pool,h⟩ l P
  obtain ⟨e,j,v,time⟩ := a _ _ _ h l P
  exact ⟨e,j,⟨pool,v⟩,time⟩

def lookup (q : Net.Machine S Z X Y) : Net.Machine (Cell X S) Z X Y :=
  fun s =>
    let r := frame q (s.1.1.1,(s.1.1.2,s.1.2),s.2)
    ((((r.1.1,r.1.2.1.1),r.1.2.1.2),r.1.2.2),r.2)

theorem lookup_checked (h : Checked Bit query) :
    Checked Bit (lookup query) := by certify_cost

theorem Responsive.lookup (a : Responsive query M z P R y v c) :
    Responsive (Stack.lookup query) M z P (Pool.Buffered M R) y v c := by
  rintro ⟨s,t⟩ x k ⟨_,h⟩ l live
  obtain ⟨e,r,tm⟩ := a _ _ _ h l live
  refine ⟨?_,r,tm⟩
  simp only [Stack.lookup,frame,e]

end GMP.Queries.Stack
