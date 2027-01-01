import FastLDMI.TS2.Front.Choose
import FastLDMI.Audit.Queue.Pairs

/-! # Flagged pivot collection

The row and flag page are obtained by four paid projections. Only a true
flag initiates tabulation of the selected column. The filter in the cost
identity is a mathematical count and is not evaluated in the program.
-/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

namespace Picks
open MM.Schur
variable {V K : Type} {m n : ℕ}

def keep (e : Fin m → V) (A : Rect K n m) (b : Flags m)
    (i : Fin m) (P : Front.Picks V K n) := do
  let y ← Pulse.read b i
  Pulse.test y (fun _ => do
    let h ← Pulse.read e i
    let z ← Pulse.tab (Strip.fin n) fun j => Pulse.cell A j i
    let u ← Pulse.join h z
    Pulse.cons u P) (fun _ => Pulse.ref P)

def collect (e : Fin m → V) (r : Report K m n) := do
  let A ← Pulse.fst r
  let g ← Pulse.snd r
  let d ← Pulse.fst g
  let b ← Pulse.fst d
  Pulse.roll (Strip.fin m).indices Pulse.ref [] (keep e A b)

theorem installed (e : Fin m → V) (r : Report K m n) :
    collect e r = Front.collect e r := by
  have u : keep e r.1 r.2.1.1 = Front.save e r := rfl
  apply same <;> simp only [collect,Front.collect,u,Pulse.bind_val,
    Pulse.bind_time,Pulse.fst,Pulse.snd]

theorem cost (e : Fin m → V) (A : Rect K n m) (b : Flags m)
    (i : Fin m) (P : Front.Picks V K n) :
    (keep e A b i P).time = if b i then 25+11*n else 7 := by
  have t : (Pulse.tab (Strip.fin n) (fun j => Pulse.cell A j i)).time = 4+n*11 := by
    change 4 + Scan.Machine.Code.visits (fun _ => 7) (List.finRange n) = _
    have w (L : List (Fin n)) : Scan.Machine.Code.visits (fun _ => 7) L = L.length*11 := by
      induction L with
      | nil => rfl
      | cons j L ih =>
        rw [Scan.Machine.Code.visits,ih,List.length_cons]
        omega
    rw [w,List.length_finRange]
  simp only [keep,Pulse.read,Pulse.bind_time,Pulse.test_time,
    Pulse.join,Pulse.cons,Pulse.ref_time,t]
  split_ifs <;> omega

theorem walk (e : Fin m → V) (A : Rect K n m) (b : Flags m) (L : List (Fin m)) :
    (Pulse.roll L Pulse.ref [] (keep e A b)).time =
    3+14*L.length+(18+11*n)*(L.filter b).length := by
  induction L with
  | nil => simp [Pulse.roll]
  | cons i L ih =>
    rw [Pulse.roll]
    simp only [Pulse.ref_val,Pulse.ref_time,cost,List.length_cons,ih,List.filter_cons]
    split_ifs <;> simp only [List.length_cons,Nat.mul_succ] <;> omega

theorem exact (e : Fin m → V) (r : Report K m n) :
    (Front.collect e r).time =
    15+14*m+(18+11*n)*((List.finRange m).filter r.2.1.1).length := by
  rw [← installed]
  simp only [collect,Pulse.bind_time,Pulse.fst,Pulse.snd,walk,
    Strip.fin,LDMI.Axis.indices,List.length_finRange]
  omega

end Picks

end
end FastLDMI.Audit.Queue
