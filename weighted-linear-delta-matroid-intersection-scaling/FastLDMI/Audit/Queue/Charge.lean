import FastLDMI.Audit.Queue.Slots

/-! # The loop over the tail contains exactly the original physical charges -/
open LDMI
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

namespace Sampling
open Scan.Machine.Code
variable {K V : Type} [Field K] [DecidableEq V] {m n a : ℕ}

theorem cells (p : Fin (m+1) → ℕ) :
    visits p (List.finRange (m+1)) =
    p 0 + 4 + visits (fun j => p j.succ) (List.finRange m) := by
  rw [List.finRange_succ,visits]
  congr 1
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,visits,ih]

theorem tail (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) (i : V) (k : Fin m) :
    (Chip.row d e get f x o i k.succ.succ).time = (payload e get i k).time := by
  simp only [Chip.row,Fin.cases_succ,Pulse.bind_time,Pulse.minus,
    Pulse.ref_time,Pulse.read,(payload_exact e get i k).2]
  omega

theorem time (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) (i : V) :
    (prepare d e get f x o i).time =
      (Pulse.tab (Strip.fin (m+2)) (Chip.row d e get f x o i)).time := by
  have c : (Chip.row d e get f x o i 0).time = (indicator d x o i (K:=K)).time := rfl
  have b : (Chip.row d e get f x o i (Fin.succ 0)).time = 13 := rfl
  simp only [prepare,Pulse.bind_time,Pulse.plus,Pulse.read,Pulse.join,
    Pulse.ref_time,Pulse.tab,Strip.fin,Axis.indices]
  rw [cells,cells]
  simp only [c,b,tail]
  omega

def rows (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) := do
  let table ← Pulse.tab d (prepare d e get f x o)
  Pulse.ref table

theorem rows_ok (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) :
    let b := rows d e get f x o
    let A := Chip.sample d e get f x o
    (∀ i, (b.val i).extent = m+2 ∧ (b.val i).atSlot = A.val i) ∧
    b.time = A.time := by
  constructor
  · exact fun i => ⟨extent d e get f x o i,atSlot d e get f x o i⟩
  · have t := funext (time d e get f x o)
    change (rows d e get f x o).time = (Chip.sample d e get f x o).time
    simp only [rows,Chip.sample,Pulse.fill,Pulse.bind_time,Pulse.ref_time]
    exact congrArg (fun a => 4+visits a d.indices + 1 + 1) t

end Sampling

end
end FastLDMI.Audit.Queue
