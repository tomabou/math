import GMP.Vault.Apply

/-! # Addresses for ordinary queries and for realized pivots -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


open Ranks.Port (result)
open GMP.Console (sheet)
open Tracks (Badge)

variable {S : Type} {F : Thick.Device W Data} {fee : ℕ → ℕ} {u : State F}
  {book : Bundle F} {front : Static W} {a : S} {l r : Query}

abbrev Tag := ℕ × ℕ × Bands.Filter
abbrev AxisAt := ℕ × ℕ × ℕ

def contact (z : Plugs.Record × Bool × ℕ) : Query :=
  (z.2.1,z.2.2,Plugs.access z)

def contactCode : Formula Bit contact := by fixed_formula [Plugs.accessCode]

def row (z : Static W × ℕ × Badge) : Header ℕ :=
  let x := contact (z.1.2.2.2.2,true,z.2.2.1)
  (z.2.1,z.1.2.2.1,x,x)

def rowCode (W : Type) : Formula Bit (row (W := W)) := by
  fixed_formula [contactCode]

def col (z : Static W × Ranks.ColAt) : Header Tag :=
  let m := Console.select (sheet z.1.1.2.2.2,z.1.2.2.2.1,z.2.2)
  let r := z.2.2.2.1.2
  let book := z.1.2.2
  (z.2.1,(book.1,m.1,Bands.pass m),
    contact (book.2.2,false,r.1),contact (book.2.2,false,r.2))

def colCode (W : Type) : Formula Bit (col (W := W)) := by
  unfold col Console.sheet
  fixed_formula [Console.selectCode,Bands.passCode,contactCode]

def mark (z : Static W × AxisAt) : Header ℕ :=
  let tape := z.1.1.2.2.1
  let page := z.1.1.1.1
  let top := (Axis.lookup (tape,page.1,z.2.2.1,z.2.2.2/page.2/2)).1
  (z.2.1,z.1.2.2.1,(false,top.1),(false,top.2))

def markCode (W : Type) : Formula Bit (mark (W := W)) := by
  fixed_formula [Axis.code]

def raw (v : ℕ × Four) : Tracks.Rays :=
  (Cords.leaves (v.1,v.2.1),Cords.leaves (v.1,v.2.2))

def rawCode : Formula Bit raw := by fixed_formula [Cords.leavesCode]

def firstRow (z : ℕ × Four × Four) := raw (z.1,z.2.1)
def firstCode : Formula Bit firstRow := by fixed_formula [rawCode]

def axes (z : ℕ × Four × Four) := (raw (z.1,z.2.1),raw (z.1,z.2.2))
def axesCode : Formula Bit axes := by fixed_formula [rawCode]
end GMP.Vault
