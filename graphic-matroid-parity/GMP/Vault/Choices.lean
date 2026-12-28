import GMP.Vault.Contacts
import GMP.Records.Routing

/-! # A selected column, a sum of two columns or a private test -/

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

def blank (n : ℕ) : Tracks.Rays := (Cords.empty n,Cords.empty n)

def choose (z : ℕ × ℕ × Tracks.Rays × Tracks.Rays) : Depth.Pair :=
  (if z.2.1 = 1 then blank z.1 else z.2.2.1,
    if z.2.1 = 0 then blank z.1 else z.2.2.2)

def chooseCode : Formula Bit choose := by fixed_formula

def convey (z : ℕ × Bands.Filter × Depth.Pair) : Depth.Choice :=
  if z.2.1.1 then (z.2.1.2,blank z.1,blank z.1) else ((0,0),z.2.2)

def conveyCode : Formula Bit convey := by fixed_formula

def column (z : Tag × Four × Four) : Depth.Choice :=
  convey (z.1.1,z.1.2.2,choose (z.1.1,z.1.2.1,axes (z.1.1,z.2)))

def columnCode : Formula Bit column := by fixed_formula [conveyCode,chooseCode,axesCode]

def ask (u : State F) (r : Tracks.Probe) :=
  Console.ask ((sheet u.1.1.2.2.2,u.2.2),r)

def askCode (F : Thick.Device W Data) :
    Formula Bit (fun z : State F × Tracks.Probe => ask z.1 z.2) :=
  Formula.focus (h := fun z : State F × Tracks.Probe =>
    ((sheet z.1.1.1.2.2.2,z.1.2.2),z.2)) (by unfold Console.sheet; certify_cost) Console.askCode

def source (F : Thick.Device W Data) (_ok : ∀ x, ((askCode F).run x).2 ≤ c) :
    Tracks.Source (State F) where
  run := (Records.computed (askCode F)).run
  checked := (Records.computed (askCode F)).checked
  rate _ := c+1
  poly := .const _

theorem asked (ok : ∀ x, ((askCode F).run x).2 ≤ c) (r : Tracks.Probe) (u : State F) :
    result ((source F ok).run (u,r)) u (ask u r) ((source F ok).rate k) :=
  Records.computed_reads (askCode F) ok u r
end GMP.Vault
