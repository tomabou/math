import Rank2.Forest.Schedule
import Rank2.OnlineMatrix.Names

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


/-- A bounded prefix compiler. One step emits one instruction and only
examines the current list heads. This also bounds the evaluator on a list
that exceeds its allocated test budget. -/
structure Tail (α : Type) where
  other : Option (List (Circuit.Sum α))
  sign : Bool
  jobs : List (Test α)

inductive Cursor (α : Type)
  | jobs (l : List (Test α))
  | block (l : List (Circuit.Sum α)) (t : Tail α)
  | line (l : List (Term α)) (r : List (Circuit.Sum α)) (t : Tail α)
  | factors (p : List α) (b : Bool) (l : List (Term α)) (r : List (Circuit.Sum α)) (t : Tail α)

variable {α : Type}
open Cursor

def step : Cursor α → Circuit.Step α × Cursor α
  | jobs [] => (.nop,jobs [])
  | jobs (q::l) => (.duplicate,block q.first ⟨some q.second,q.negate,l⟩)
  | block [] ⟨none,b,l⟩ => (.result b,jobs l)
  | block [] ⟨some s,b,l⟩ => (.exchange,block s ⟨none,b,l⟩)
  | block (q::r) t =>
    match q.terms with
    | [] => (.finish,block r t)
    | a::l => (.start,factors a.factors a.neg l r t)
  | line [] r t => (.finish,block r t)
  | line (a::l) r t => (.start,factors a.factors a.neg l r t)
  | factors [] b l r t => (.collect b,line l r t)
  | factors (a::p) b l r t => (.times a,factors p b l r t)

noncomputable def Tail.code (t : Tail α) : List (Circuit.Step α) :=
  (match t.other with
   | none => []
   | some z => .exchange :: track z) ++ (.result t.sign :: compile t.jobs)

noncomputable def finish (l : List (Term α)) (r : List (Circuit.Sum α)) (t : Tail α) :=
  l.flatMap Term.compile ++ .finish :: (track r ++ t.code)

noncomputable def code : Cursor α → List (Circuit.Step α)
  | jobs l => compile l
  | block l t => track l ++ t.code
  | line l r t => finish l r t
  | factors p b l r t => p.map .times ++ .collect b :: finish l r t

theorem advance (v : Cursor α) : code v = [] ∧ step v = (.nop,v) ∨
    code v = (step v).1 :: code (step v).2 := by
  cases v with
  | jobs l =>
    cases l with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons x l =>
      right
      simp [code,step,compile,Test.compile,Tail.code,List.append_assoc]
  | block s t =>
    right
    cases s with
    | nil =>
      obtain ⟨_|z,b,l⟩ := t <;> simp [step,code,track,Tail.code]
    | cons q r =>
      obtain ⟨_|⟨b,p⟩,l⟩ := q <;>
        simp [code,step,finish,Circuit.Sum.compile,Term.compile,track,List.append_assoc]
  | line s r t =>
    right
    cases s <;> simp [code,step,finish,Term.compile,List.append_assoc]
  | factors p b l r t =>
    right
    cases p <;> rfl

end Rank2.OnlinePack

