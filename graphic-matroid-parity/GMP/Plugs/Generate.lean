import GMP.Recover.Correction
import GMP.Common.Names
import GMP.Structures.Generate

/-!
# Reading the two ends of a virtual position

The records are stored in increasing order of level. Restore
entrance and exit order before translating the endpoints.
A zero name represents the zero vector. Both cells are retained,
including at a source and on the two sides of the central pair.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

abbrev Units := ℕ × ℕ
abbrev Ports := Units × Units
abbrev Request := Bool × Ports × ℕ × ℕ
abbrev Index := ℕ × Directory

def entrance (a : Meta) := if a.entranceHigh then a.hi else a.lo
def exitName (a : Meta) := if a.entranceHigh then a.lo else a.hi

def units (L : Library) (i : ℕ) : Units :=
  if i = 0 then (0,0) else Probe.code L.1.1 i

/-- On a scanned high exit, the cut number in the request is
the innermost cut and the last field is the exit's own level. -/
def request (z : Index × ℕ) : Request :=
  let a := Meta.readAt z.1.2.2 z.2
  let x := exitName a
  let L := z.1.2.1
  let g := (packet (L.1,x)).2.2.2.1
  (decide (a.kind = 3) && decide (z.1.1 < g),
    (units L (entrance a),units L x),innermost (L,x),g)

def readRequest : Formula Bit request := by fixed_formula

def chosen (L : Library) (r : Request) : Ports :=
  if r.1 then (r.2.1.1,(Common.names (L,r.2.1.2.1,r.2.2.1,r.2.2.2)).1.2)
  else r.2.1

def translate (z : Index × ℕ) : Run (Index × Ports) :=
  Cost.bind (readRequest.run z) fun r =>
  branch (ret r.1)
    (fun _ =>
      let b := frame Common.names
        (((z.1.1,z.1.2.2),r.2.1.1),z.1.2.1,r.2.1.2.1,r.2.2.1,r.2.2.2)
      (((b.1.1.1.1,b.1.2.1,b.1.1.1.2),b.1.1.2,b.1.2.2),b.2))
    (fun _ => ret (z.1,r.2.1))

theorem translate_checked : Checked Bit translate := by
  certify_cost [readRequest.check,Common.names_checked]

end GMP.Plugs

/-!
# A single scan materializes all virtual probes

Each request performs at most one binary climb in a library
shared throughout the entire batch.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

def listAt (z : Index) (i : ℕ) :=
  chosen z.2.1 (request (z,i))

theorem translates (z : Index) (i : ℕ) :
    let r := request (z,i)
    translate (z,i) = ((z,listAt z i),
      (readRequest.run (z,i)).2 +
        (if r.1 then (Common.names (z.2.1,r.2.1.2.1,r.2.2.1,r.2.2.2)).2 else 0) + 2) := by
  have same (L : Library) (u v f : ℕ) : (Common.names (L,u,v,f)).1.1 = L := by
    rw [Common.names_spec,point_eq]
  by_cases h : (request (z,i)).1 = true <;>
    simp [translate,Cost.bind,branch,ret,readRequest.value,h,frame,same,listAt,chosen,
      add_assoc]

theorem times :
    ∃ c, ∀ z : Index, ∀ n,
      Calls translate z n (listAt z) (c*(1+z.2.1.2.1)) := by
  obtain ⟨a,base⟩ := readRequest.bounded
  obtain ⟨b,cap⟩ := Common.names_price
  refine ⟨a+b+2,fun z n i _ => ?_⟩
  rw [translates]
  refine ⟨rfl,?_⟩
  dsimp only
  generalize request (z,i) = r
  have := base (z,i)
  have := cap z.2.1 r.2.1.2.1 r.2.2.1 r.2.2.2
  have := Nat.le_mul_of_pos_right a (show 0 < 1+z.2.1.2.1 by omega)
  rw [Nat.add_mul,Nat.add_mul]
  split <;> omega

abbrev Store := Array Ports
def empty : Ports := ((0,0),(0,0))

def generate (z : Index) : Run (Index × Store) :=
  Cost.bind (Cost.size z.2.2) fun n => fill translate empty (n,z)

theorem generate_checked : Checked Bit generate := by
  certify_cost [fill_checked (by certify_cost : Scalar Bit Ports) translate_checked empty]

def Materialized (z : Index) (w : Store) := Reads w z.2.2.size (listAt z)

theorem generation :
    ∃ c, ∀ z : Index,
      let u := generate z
      u.1.1 = z ∧ Materialized z u.1.2 ∧ u.2 ≤ 5+z.2.2.size*(c*(1+z.2.1.2.1)+7) := by
  obtain ⟨c,fee⟩ := times
  refine ⟨c,fun z => ?_⟩
  obtain ⟨a,b,t⟩ := (fee z z.2.2.size).spec empty
  simp only [generate,Cost.bind,Cost.size]
  exact ⟨a,b,by omega⟩

end GMP.Plugs
