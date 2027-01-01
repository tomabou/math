import FastLDMI.Blocking.Pipe.Tree.Ends

/-! Runtime argument and result of one speculative descent period. Stacks are represented newest first. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

structure Stack (N : ℕ) (K : Type) where
  /-- Logical order. Runtime uses a shared list in reverse order. -/
  path : List (Group N K)
  date : ℕ
  table : Physical N K

structure Trial (N : ℕ) (K : Type) where
  path : List (Group N K)
  left : Fin N
  right : Fin N
  date : ℕ

inductive Record (N : ℕ) (K : Type)
  | retire (group : Group N K) (death : ℕ)
  | ask (pair : Trial N K)

structure Forecast (N : ℕ) (K : Type) where
  records : List (Record N K)
  finish : Stack N K

abbrev Authority (N : ℕ) (K : Type) := Ticket (Trial N K) N

def stampAt (i : Fin N) (b : ℕ) : Fin N := if h : b < N then ⟨b,h⟩ else i

def Trial.ticket (r : Trial N K) : Authority N K :=
  ⟨r,stampAt r.left r.date,stampAt r.right (r.date+1)⟩

def Record.post : Record N K → Option (Authority N K)
  | .retire .. => none
  | .ask r => some r.ticket

def Forecast.columns (f : Forecast N K) :=
  f.records ++ f.finish.path.map (fun X => Record.retire X N)

def Forecast.claims (f : Forecast N K) := f.records.filterMap Record.post

def Forecast.empty (y : Stack N K) : Forecast N K := ⟨[],y⟩

def Forecast.prepend (f : Forecast N K) (X : Group N K) (b : ℕ) : Forecast N K :=
  ⟨Record.retire X b :: f.records,f.finish⟩

def Forecast.post (f : Forecast N K) (X : Group N K) (r : Trial N K) : Forecast N K :=
  ⟨Record.retire X r.date :: Record.ask r :: f.records,f.finish⟩

end
end FastLDMI.Blocking.Tree
