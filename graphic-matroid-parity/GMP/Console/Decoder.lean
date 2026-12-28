import GMP.Console.Selection
import GMP.Records.Gather
import GMP.Panels.Thick.Interface

/-!
# Decoding the two entries on the current corrected tour

One read locates the three virtual faces.  The two invocations of
the corrected entry algorithm use the same arrays successively.
Only their two scalar results and the logical row leave the decoder.
-/

namespace GMP.Console

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Queries
open GMP.Panels.Thick (Device ShelfDay)

variable {W E A : Type}

abbrev Entry (A : Type) := Posts.Local A (Axis.Face × Axis.Face) Bit
abbrev Desk (F : Device W E) := ShelfDay W F.D F.Y × E
abbrev Shelf (F : Device W E) := Desk F × Records.Tables

def face (z : Plugs.Record × Bool × ℕ) : Axis.Face :=
  (z.2.2,Plugs.access z)

def faceCode : Formula Bit face := by fixed_formula [Plugs.accessCode]

abbrev Triple := Axis.Face × Axis.Face × Axis.Face

def format (z : ℕ × Records.Tables × Records.Crossing) : Triple :=
  let R := z.2.1.2.2.2
  let key := z.2.2.1.1
  let addr := z.2.2.2.1/z.1
  (face (R,false,key.2.1),face (R,false,key.2.2),face (R,true,addr))

def formatCode : Formula Bit format := by fixed_formula [faceCode]

def reports (p : Entry A) (d : ℕ)
    (z : (A × Records.Tables) × Records.Crossing) : Run ((A × Records.Tables) × Posts.Data) :=
  Cost.bind (formatCode.run (d,z.1.2,z.2)) fun f =>
  Cost.bind (frame p.run ((z.1.2,f.2),z.1.1,f.1,f.2.2)) fun a =>
  Cost.bind (frame p.run ((a.1.1,a.1.2.2.1,a.2.2),a.2.1,a.1.2)) fun b =>
  ret ((b.2.1,b.1.1),b.1.2.1,(b.1.2.2,b.2.2),false,false)

theorem reports_checked (p : Entry A) (d : ℕ) : Checked Bit (reports p d) := by
  certify_cost [p.checked,formatCode.check]

def decode (F : Device W E) (d : ℕ) : Posts.Decode Tracks.Badge (Shelf F) :=
  ⟨reports F.entry d,reports_checked F.entry d⟩

noncomputable def overhead := formatCode.bounded.choose + 3

noncomputable def cost (F : Device W E) (n : ℕ) := 2*F.cost n + overhead

theorem reports_spec {d c : ℕ} {p : Entry A} {env : A} {table : Records.Tables}
    {a : Records.Crossing} {x y z : Axis.Face} {u v : Bit}
    (form : format (d,table,a) = (x,y,z))
    (e : Posts.Reads p env (x,z) u c) (f : Posts.Reads p env (y,z) v c) :
    let r := reports p d ((env,table),a)
    r.1 = ((env,table),z.1,(u,v),false,false) ∧ r.2 ≤ 2*c+overhead := by
  obtain ⟨e₁,e₂⟩ := e
  obtain ⟨f₁,f₂⟩ := f
  have t := formatCode.bounded.choose_spec (d,table,a)
  simp only [reports,Cost.bind,formatCode.value,form,frame,e₁,f₁,ret]
  exact ⟨True.intro,by unfold overhead; omega⟩

end GMP.Console
