import FastLDMI.TS2.Write.Paint

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Write

open Physical
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {a n m l : ℕ} {s : Bool} {r i j b c : Fin a}
    {z y x : State a K} {E : Clock.Edits a K}

variable {R : Fin a → Value K}

variable {d : Fin n → Fin a} {V : Fin n → Value K}

abbrev Package (a : ℕ) (K : Type) := Clock.Result (State a K) a K

def Stamp (p : Package a K) (x : State a K) (l : ℕ) :=
  p.1.grade = x.grade + Clock.delta p.2 ∧ p.2.length = l ∧ p.1.height = x.height

def patch (s : Bool) (d : Fin n → Fin a) (r : Fin a) (V : Fin n → Value K)
    (p : Package a K) : Pulse (Package a K) := do
  let z ← Pulse.fst p
  let e ← Pulse.snd p
  let f ← copy s z r
  let R ← paint d V f (List.finRange n)
  let q ← emit s z r R
  let a ← Pulse.cons q e
  let y ← line s z r R
  Pulse.join y a

theorem patch_time (s : Bool) (d : Fin n → Fin a) (r : Fin a) (V : Fin n → Value K)
    (p : Package a K) :
    (patch s d r V p).time ≤ 60+a*120+n*19 := by
  have x := copy_ok s p.1 r
  let y := (paint d V (get s p.1 r) (List.finRange n)).val
  have u := paint_time d V (get s p.1 r)
  have v := (emit_ok s p.1 r y).2
  have t : (line s p.1 r y).time ≤ 3+a*56 := by
    simpa only [List.length_finRange] using assign_time s p.1 r y (List.finRange a)
  simp only [patch,bind_time,bind_val,Pulse.fst,Pulse.snd,Pulse.join,Pulse.cons,x.1]
  unfold y at v t
  linarith only [x.2,u,v,t,Nat.zero_le a]

theorem patch_val (s : Bool) (d : Fin n → Fin a) (r : Fin a) (V : Fin n → Value K)
    (p : Package a K) :
    let R := (paint d V (get s p.1 r) (List.finRange n)).val
    (patch s d r V p).val = ((line s p.1 r R).val,tag s p.1 r R :: p.2) := by
  have v (R : Fin a → Value K) : (emit s p.1 r R).val = tag s p.1 r R := (emit_ok ..).1
  simp only [patch,bind_val,Pulse.fst,Pulse.snd,Pulse.join,Pulse.cons,(copy_ok s p.1 r).1,v]

end Write

end
end FastLDMI.TS2
