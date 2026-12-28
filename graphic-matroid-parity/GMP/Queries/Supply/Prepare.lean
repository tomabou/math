import GMP.Queries.Supply.Records

/-!
# The complete input to a graph opening

All tables and constants passed to the graph are outputs of
checked routines. The opening never materializes rows for
unused slots in the local input pool.
-/

namespace GMP.Queries.Supply

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item Entry Entries Tuple Guide)
open Keys (Bit)
open Ordered (Table)

abbrev Context (Z : Type) := Z → Run (Z × ℕ × Anchor.Scale × Table)

variable {A Z : Type} {d c u : ℕ} {z : Z} {b : A}
  {f : Item A → Tuple (d+1)} {p : Labeler Z A d} {ctx : Context Z}
  {g : Guide A d} {P : Item A → Prop} {E : Bridge.Config} {q : Table}

def prepare (b : A) (ctx : Context Z) (p : Labeler Z A d) : Stack.Supply A Z d :=
  fun s =>
  Cost.bind (frame ctx s) fun v =>
  let r := frame (fill b p) (v.2.2,v.1,v.2.1)
  ((r.1.2.1,(r.1.2.1.1.1.1,r.1.1.1),r.1.1.2.1,r.1.1.2.2,r.1.2.2),r.2)

theorem prepare_checked (a : Scalar Bit A) (h : Checked Bit ctx) (v : Checked Bit p)
    (b : A) : Checked Bit (prepare b ctx p) := by
  certify_cost [fill_checked a v b]

structure Opens (ctx : Context Z) (z : Z) (E : Bridge.Config) (g : Guide A d)
    (q : Table) (u : ℕ) : Prop where
  out : (ctx z).1 = (z,E.h,g.scale,q)
  cost : (ctx z).2 ≤ u

def Covers (p : Labeler Z A d) (z : Z) (f : Item A → Tuple (d+1)) (P : Item A → Prop)
    (c : ℕ) := ∀ i, P i → (p (z,i)).1 = (z,f i) ∧ (p (z,i)).2 ≤ c

def Admission (E : Bridge.Config) (g : Guide A d) (q : Table)
    (P : Item A → Prop) (f : Item A → Tuple (d+1)) :=
  ∀ x, Legal E.M x → Stack.On P x → Anchor.Admission E g q (x.map (annotate f))

def fee (u c : ℕ) : Stack.Fee := ⟨u+4,4+c+8⟩

theorem provides (out : Opens ctx z E g q u) (read : Covers p z f P c)
    (ad : Admission E g q P f) (b : A) :
    Stack.Provides (prepare b ctx p) b z E P g (fee u c) := by
  intro v x pool l on
  have a : Writes p z x f c := fun i hi => read i (on i hi)
  obtain ⟨back,rows,time⟩ := a.fill l pool b
  have price := out.cost
  simp only [prepare,Cost.bind,frame,out.out,back,pool.slots.card]
  refine ⟨True.intro,?_,q,_,rfl,?_,?_⟩
  · simp only [fee,Stack.Fee.eval]; omega
  · rw [rows]; exact ad x l on
  · rw [rows]; exact preserves f x

end GMP.Queries.Supply
