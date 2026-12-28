import GMP.Queries.Pool.Buffered
import GMP.Queries.Marks.Serve

/-!
# One interval, two sources of rows for its children

The child sees the marked occurrences, stripped of the parent's
local coordinates, and all rows bypassing the graph. The address
of a bypass depends only on its original slot. In particular the
two sources never contend for an address.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index
open Keys (Bit)

variable {A B S : Type}

abbrev Edge (A B : Type) := Marks.Head (A × B)
abbrev Base (A B : Type) := ℕ × ℕ × A × B

def thin (x : Edge A B) : Row A := (x.1,x.2.2.2.1)
def left (x : Row (A × B)) : Row A := (2*x.1,x.2.1)
def right (x : Row A) : Row A := (2*x.1+1,x.2)

def input (v : Multiset (Edge A B)) (b : Multiset (Row A)) := v.map thin + b
def output (x : Multiset (Row (A × B))) (b : Multiset (Row A)) := x.map left + b.map right

def marks (p : Handler (Row A) S) : Handler (Row (A × B)) S :=
  fun z =>
  Cost.bind (Cost.mul 2 z.2.2.1) fun i =>
  p (z.1,z.2.1,i,z.2.2.2.1)

def bypass (p : Handler (Row A) S) : Handler (Row A) S :=
  fun z =>
  Cost.bind (Cost.mul 2 z.2.2.1) fun i =>
  Cost.bind (Cost.add i 1) fun j =>
  p (z.1,z.2.1,j,z.2.2.2)

variable {p : Handler (Row A) S} {R : Account (Row A) S}
  {M K c : ℕ} {x : Multiset (Row (A × B))} {b : Multiset (Row A)}

theorem marks_checked (a : Scalar Bit A) (_e : Scalar Bit B) (v : Checked Bit p) :
    Checked Bit (marks (B := B) p) := by certify_cost

theorem bypass_checked (a : Scalar Bit A) (v : Checked Bit p) :
    Checked Bit (bypass p) := by certify_cost

theorem output_legal (l : Legal K x) (r : Legal M b) :
    Legal (2*K+2*M) (output x b) := by
  apply Marks.plus
  · exact Marks.scalar_names (K := 2*K+2*M) l (fun i => 2*i) (fun z => z.2.1)
      (by intro i j e; dsimp at e; omega) (by intro i h; omega)
  · exact Marks.scalar_names (K := 2*K+2*M) r (fun i => 2*i+1) (fun z => z.2)
      (by intro i j e; dsimp at e; omega) (by intro i h; omega)
  · intro a ha y hy
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hy
    unfold left right
    dsimp; omega

theorem marks_spec (h : Funded p (Legal (2*K+2*M)) R c) (l : Legal M b) :
    Funded (marks (B := B) p) (Legal K) (fun s y => R s (output y b)) (c+2) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro s u v ⟨op,z⟩ k a f g t
  have cmd : Toggle (op,left z) (output u b) (output v b) := by
    cases op <;> simp only [Toggle,Bool.false_eq_true,ite_false,ite_true] at t ⊢ <;>
      simp [t,output]
  obtain ⟨j,r,tm⟩ := h.change a (output_legal f l) (output_legal g l) cmd
  refine ⟨j,r,?_⟩
  change 1+(p (s,op,left z)).2+1+j ≤ _
  omega

theorem bypass_spec (h : Funded p (Legal (2*K+2*M)) R c) (l : Legal K x) :
    Funded (bypass p) (Legal M) (fun s y => R s (output x y)) (c+4) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro s u v ⟨op,z⟩ k a f g t
  have cmd : Toggle (op,right z) (output x u) (output x v) := by
    cases op <;> simp only [Toggle,Bool.false_eq_true,ite_false,ite_true] at t ⊢ <;>
      simp [t,output]
  obtain ⟨j,r,tm⟩ := h.change a (output_legal l f) (output_legal l g) cmd
  refine ⟨j,r,?_⟩
  change 1+(1+(p (s,op,right z)).2+1)+1+j ≤ _
  omega

end GMP.Queries.Bridge
