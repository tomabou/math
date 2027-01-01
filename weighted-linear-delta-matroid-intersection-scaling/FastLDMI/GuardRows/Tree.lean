import FastLDMI.GuardRows.Match
import FastLDMI.Window.Cells.Erase

/-! Use a fresh set of arbitrary scratch arrays at every internal node. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

open Arbor
variable [DecidableEq V] [Field K]

/-- A mathematical quantifier on initial memory contents. No index or
    path to a scratch array has to be computed while walking the tree. -/
def Memory (V K : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => Scratch V K × (V → Memory V K k)

abbrev ForestMemory (v : Axis V) (K : Type) := V → Memory V K v.len

def layer (v : Axis V) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (p : Cells.Block V K) (old : Scratch V K) : Result (Twig V K) :=
  let r := Cells.vector v f
  let m := Cells.vector v b.m
  let q := Cells.vector v b.q
  let s := expose (build v C m.value b.B old)
  let a := Cells.tree v C m.value p
  ⟨.fork l r.value ⟨m.value,q.value,s.value⟩ a.value,
    r.cost+m.cost+q.cost+s.cost+a.cost+64⟩

def node (v : Axis V) : (k : ℕ) → Memory V K k → Finset V → Twig V K → Result (Twig V K)
  | 0,_,_,_ => Cells.point V K
  | _+1,_,_,.point => Cells.point V K
  | _+1,_,C,.pair R J => Cells.onPair v C R J
  | k+1,old,C,.fork l f b a =>
    layer v C l f b (fun D i => node v k (old.2 i) D (a i)) old.1

def forest (v : Axis V) (C : Finset V) (x : Store V K) (old : ForestMemory v K) :
    Result (Store V K) :=
  let p := Cells.tree v C x.m fun D i => node v v.len (old i) D (x.nodes i)
  ⟨⟨x.toBed,p.value⟩,p.cost+32⟩

def install [Fintype V] (v : Axis V) (x : Store V K) (old : ForestMemory v K) :
    Result (Store V K) :=
  let p := forest v univ x old
  let b := Cells.copyBed v x.toBed
  ⟨⟨b.value,p.value.nodes⟩,p.cost+b.cost+32⟩

variable [Fintype V]

theorem layer_eq (v : Axis V) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (p : Cells.Block V K) (old : Scratch V K) :
    layer v C l f b p old = Cells.layer v C l f b p := by
  simp only [layer,cross_eq]
  rfl

theorem node_eq (v : Axis V) (k : ℕ) (old : Memory V K k) (C : Finset V) (t : Twig V K) :
    node v k old C t = Cells.node v k C t := by
  induction k generalizing C t with
  | zero => rfl
  | succ k ih =>
    cases t <;> simp only [node,Cells.node,layer_eq,ih]

theorem forest_eq (v : Axis V) (C : Finset V) (x : Store V K) (old : ForestMemory v K) :
    forest v C x old = Cells.forest v C x := by
  simp only [forest,node_eq]
  rfl

theorem install_eq (v : Axis V) (x : Store V K) (old : ForestMemory v K) :
    install v x old = Cells.install v x := by
  simp only [install,forest_eq]
  rfl

end
end FastLDMI.GuardRows
