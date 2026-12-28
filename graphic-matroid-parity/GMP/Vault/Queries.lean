import GMP.Vault.Rates
import GMP.Depth.Issued

/-! # Cost and result for each operation of the feed -/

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

variable {total : Thick.Total F F.cost} {rate : Formulas W c}
  {ℓ ℓ' : Tracks.Ledger G} {w : Tracks.Badge} {signal : Request}
  {U U' : Thresholds.Journal} {out : Depth.Choice} {H : ℕ}

def page (u : State F) (i : ℕ) (w : Badge) :=
  value F u.1.2 firstRow (row (view u,i,w))

def response (u : State F) (i j : ℕ) (r : Request) :=
  value F u.1.2 column (col (view u,i,j,r))

def wrote (u : State F) (i t j : ℕ) :=
  value F u.1.2 axes (mark (view u,i,t,j))

def calendar (u : State F) (ℓ : Tracks.Ledger G) (U : Thresholds.Journal) : Depth.Calendar G :=
  ⟨ℓ,U,page u,wrote u⟩

attribute [local irreducible] run value

theorem row_spec (total : Thick.Total F F.cost) (rate : Formulas W c)
    (ok : Priced u.1.2 i (F.cost n)) (w : Badge) :
    result ((feed F total rate).row (u,i,w)) u (page u i w) (due F c (Tracks.width n)) := by
  have a := ran (u := u) (x := (i,w)) (rowCode W) firstCode rate.row rate.first ok
  exact ⟨a.1,a.2.trans (enough F n c)⟩

theorem col_spec (total : Thick.Total F F.cost) (rate : Formulas W c)
    (ok : Priced u.1.2 i (F.cost n)) (j : ℕ) (r : Request) :
    result ((feed F total rate).col (u,i,j,r)) u (response u i j r)
      (due F c (Tracks.width n)) := by
  have a := ran (u := u) (x := (i,j,r)) (colCode W) columnCode rate.col rate.column ok
  exact ⟨a.1,a.2.trans (enough F n c)⟩

theorem mark_spec (total : Thick.Total F F.cost) (rate : Formulas W c)
    (ok : Priced u.1.2 i (F.cost n)) (t j : ℕ) :
    result ((feed F total rate).mark (u,i,t,j)) u (wrote u i t j)
      (due F c (Tracks.width n)) := by
  have a := ran (u := u) (x := (i,t,j)) (markCode W) axesCode rate.mark rate.axes ok
  exact ⟨a.1,a.2.trans (enough F n c)⟩
end GMP.Vault
