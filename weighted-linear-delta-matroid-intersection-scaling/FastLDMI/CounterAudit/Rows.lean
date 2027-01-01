import FastLDMI.Arms.DNS.Classes

/-! Compute cached component sizes in the same append and lookup charges. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

/-- List pointer with a cached length. The mathematical packing map
`view` appears only on the specification side. -/
structure Sized (A : Type) where
  data : List A
  size : ℕ

def view (l : List A) : Sized A := ⟨l,l.length⟩

def observe (p : A → B) (x : Measured A) : Measured B := ⟨p x.result,x.time⟩

structure Table (V : Type) where
  name : V → V
  row : V → Sized V

def pack (c : Cells V) : Table V := ⟨c.name,fun i => view (c.cell i)⟩

variable [DecidableEq V]

theorem store (f : A → B) (d : V → A) (i : V) (x : A) :
    Function.update (fun j => f (d j)) i (f x) = fun j => f (Function.update d i x j) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  simp [e]

theorem deposited (f : A → B) (d : V → A) (g : V → Measured A) (l : List V) :
    scatter (fun j => f (d j)) (fun i => observe f (g i)) l =
    observe (fun z i => f (z i)) (scatter d g l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [scatter,scatter,ih]
    simp only [observe,store]

/-- The output of the second scatter stores a singleton and its size.
The constant on the unaccessed complement denotes empty space. -/
def base (l : List V) : Measured (Table V) :=
  let r := scatter id (fun i => ⟨i,2⟩) l
  let s := scatter (fun _ => (⟨[],0⟩ : Sized V)) (fun i => ⟨⟨[i],1⟩,4⟩) l
  ⟨⟨r.result,s.result⟩,r.time+s.time+6⟩

theorem base_ok (l : List V) : base l = observe pack (Cells.base l) := by
  let g (i : V) : Measured (List V) := ⟨[i],4⟩
  have s := deposited view (fun _ => []) g l
  change scatter (fun _ => (⟨[],0⟩ : Sized V)) (fun i => ⟨⟨[i],1⟩,4⟩) l = _ at s
  unfold base
  rw [s]
  rfl

/-- One addition of the two stored sizes, even when many cells move.
It occupies the add slot in Cells.append. -/
def append (c : Table V) (i j : V) : Measured (Table V) :=
  let a := c.row i
  let b := c.row j
  let z := Cells.move j c.name b.data a.data
  let r := Function.update c.row i ⟨[],0⟩
  ⟨⟨z.result.1,Function.update r j ⟨z.result.2,a.size+b.size⟩⟩,z.time+15⟩

theorem append_ok (c : Cells V) (i j : V) :
    append (pack c) i j = observe pack (c.append i j) := by
  let z := Cells.move j c.name (c.cell j) (c.cell i)
  have e : (⟨z.result.2,(c.cell i).length+(c.cell j).length⟩ : Sized V) = view z.result.2 := by
    dsimp only [z,view]
    rw [Cells.move_cell,List.length_append]
  change (Measured.mk (Table.mk z.result.1
    (Function.update (Function.update (fun x => view (c.cell x)) i (view [])) j
      ⟨z.result.2,(c.cell i).length+(c.cell j).length⟩)) (z.time+15)) = _
  rw [e,store,store]
  rfl

def fuse (c : Table V) (i j : V) : Measured (Table V) :=
  let x := c.name i
  let y := c.name j
  let a := if (c.row x).size ≤ (c.row y).size then append c x y else append c y x
  ⟨a.result,a.time+Cells.fuseFee⟩

theorem fuse_ok (c : Cells V) (i j : V) :
    fuse (pack c) i j = observe pack (c.fuse i j) := by
  simp only [fuse,Cells.fuse,append_ok]
  dsimp only [pack,view]
  split <;> rfl

end Sizes
end
end FastLDMI.CounterAudit
