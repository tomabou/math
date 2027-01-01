import FastLDMI.Global.Manual.Budget

/-! # Generating the actual preorder list and continuation marks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


def stamp (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) (n l u : ℕ)
    (p : Option (Plan V W K)) (s : Script V W K) := do
  let a ← Pulse.le l u
  let b ← Pulse.le u l
  let y ← Pulse.both a b
  let _ ← ref C
  let _ ← ref h
  let _ ← ref q
  let _ ← ref t
  let node ← ref (Node.mk C h q t)
  let _ ← ref n
  let _ ← ref l
  let _ ← ref p
  let row ← ref (Entry.mk node n l y p)
  Pulse.cons row s

theorem stamp_val (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) (n l u : ℕ)
    (p : Option (Plan V W K)) (s : Script V W K) :
    (stamp C h q t n l u p s).val = (Entry.mk ⟨C,h,q,t⟩ n l (decide (u=l)) p)::s := by
  simp only [stamp,bind_val,ref_val,Pulse.cons]
  congr 2
  exact Bool.eq_iff_iff.mpr (by rw [Pulse.both_val];simp [Pulse.le];omega)

theorem stamp_time (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) (n l u : ℕ)
    (p : Option (Plan V W K)) (s : Script V W K) :
    (stamp C h q t n l u p s).time = 35 := by
  simp only [stamp,bind_time,ref_time,Pulse.cons,Pulse.le,Pulse.both,test_time,ite_self]

def crown (v : Axis V) (u : ℕ) (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K)
    (p : Plan V W K) (k : ℕ → Children V W K) := do
  let n ← ref p.n
  let b ← Depot.log n
  let w ← ref p.sheet
  let s ← ref w.sons
  let a ← ref p.child
  let l ← order v s a
  let x ← ref w.x
  let m ← ref x.m
  let r ← scan v C m (k b) l
  stamp C h q t n b u (some p) r

def route (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (u : ℕ) (C : Finset V) (h : V) (q : V → ℤ) :
    Twig V K → Pulse (Script V W K)
  | .point => do
    let _ ← ref false
    stamp C h q .point 1 0 1 none []
  | .pair F J => do
    let _ ← ref true
    let _ ← ref F
    let _ ← ref J
    stamp C h q (.pair F J) 2 0 1 none []
  | .fork l φ x a => do
    let _ ← ref true
    let _ ← ref l
    let _ ← ref φ
    let _ ← ref x
    let _ ← ref a
    let r ← Slate.start v ω d C h x φ l
    crown v u C h q (.fork l φ x a) r fun t i D => do
      let _ ← Pulse.read a i
      route v ω d t D i x.q (a i)

def execute (v : Axis V) (ω : Axis W) (d : Depot.Grid V W) (C : Finset V) (x : Store V K) := do
  let m ← ref x.m
  let q ← ref x.q
  let t ← ref x.nodes
  let l ← Slate.children v C m
  scan v C m (fun i D => do
    let y ← Pulse.read t i
    route v ω d 0 D i q y) l

end
end FastLDMI.Global.Manual
