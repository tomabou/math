import GMP.Queries.Stack.Descend

/-!
# A layer and its immediate child

There is just one pool for the edge occurrences passed from
parent to child. The dormant child's private storage is kept
separate while the parent opens or closes.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active)
open Keys (Bit)

abbrev Layer (a d : ℕ) (A S : Type) := Node a d A (Cell (Item A) S)

variable {A S Y : Type} {a d b u k : ℕ}
  {E : Bridge.Config} {t : Anchor.Test a d A Y} {g : Guide A d}
  {s : Layer a d A S} {x : Multiset (Row (Item A))} {r : S → Prop}

def split (s : Layer a d A S) : Anchor.Local a d A × S :=
  ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),s.2.2.2.2)

def link (s : Anchor.Local a d A × S) : Layer a d A S :=
  (s.1.1,s.1.2.1,s.1.2.2.1,s.1.2.2.2,s.2)

def dormant (E : Bridge.Config) (t : Anchor.Test a d A Y) (r : S → Prop)
    (s : Layer a d A S) : Prop :=
  Anchor.Idle E t (split s).1 ∧ r (split s).2

theorem paused :
    Active E t g b u (Pool.Buffered (E.capacity a) (idle r)) s x k ↔
      Active E t g b u (free (Pool.Valid (E.capacity a))) (split s).1 x k ∧ r (split s).2 := by
  constructor
  · rintro ⟨e,f,v,V,j,m,ok,sub,cv,⟨W,B,i,l,eq,hld,w⟩,v₀⟩
    obtain ⟨P,vis,pool,child⟩ := hld.expose
    exact ⟨⟨e,f,v,V,j,m,ok,sub,cv,⟨W,B,i,l,eq,
      vis.attach (R' := free (Pool.Valid (E.capacity a))) pool,w⟩,v₀⟩,child⟩
  · rintro ⟨⟨e,f,v,V,j,m,ok,sub,cv,⟨W,B,i,l,eq,hld,w⟩,v₀⟩,child⟩
    obtain ⟨P,vis,pool⟩ := hld.expose
    exact ⟨e,f,v,V,j,m,ok,sub,cv,⟨W,B,i,l,eq,vis.attach
      (w := s.2.2.2) (R' := Pool.Buffered (E.capacity a) (idle r)) ⟨pool,child⟩,w⟩,v₀⟩

variable {X Z T : Type} {P : X → Prop} {M : ℕ} {z z' z'' : Z}
  {R Q U : Cache X T} {p q : Stack.Move T Z} {f g' : Fee}

def chain (p q : Stack.Move T Z) : Stack.Move T Z :=
  fun w => Cost.bind (p w) q

theorem chain_checked (hp : Checked Bit p) (hq : Checked Bit q) :
    Checked Bit (chain p q) := .pipe hp hq

def Fee.join (f g : Fee) : Fee := (f.add g).plus 1

theorem Transition.chain (h : Transition p M z z' P R Q f)
    (e : Transition q M z' z'' P Q U g') :
    Transition (Stack.chain p q) M z z'' P R U (f.join g') := by
  intro s x k start l active
  obtain ⟨back,j,mid,tm⟩ := h _ _ _ start l active
  obtain ⟨out,i,done,cost⟩ := e _ _ _ mid l active
  have eq : (p (s,z)).1 = ((p (s,z)).1.1,z') := Prod.ext rfl back
  simp only [Stack.chain,Cost.bind,Fee.join,Fee.eval_plus,Fee.eval_add]
  rw [eq]
  exact ⟨out,i,done,by omega⟩

end GMP.Queries.Stack
