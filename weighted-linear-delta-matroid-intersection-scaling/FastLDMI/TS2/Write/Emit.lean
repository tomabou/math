import FastLDMI.TS2.Write.Delta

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

def tag (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) : Clock.Edit a K :=
  if s then (Star.unitVec K r,diff s z r R) else (diff s z r R,Star.unitVec K r)

theorem line_eq (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) :
    let v := tag s z r R
    (line s z r R).val.grade = z.grade + vecMulVec v.1 v.2 := by
  ext i j
  cases s
  · have b := congrArg Prod.fst (line_read false z r R j i)
    by_cases h : j = r
    · subst j
      simp [get,atCell] at b
      simp [tag,b,Star.unitVec,vecMulVec,diff,get,atCell]
    simp [get,atCell,h] at b
    simp [tag,b,Star.unitVec,vecMulVec,h]
  have b := congrArg Prod.fst (line_read true z r R i j)
  by_cases h : i = r
  · subst i
    simp [get,atCell] at b
    simp [tag,b,Star.unitVec,vecMulVec,diff,get,atCell]
  simp [get,atCell,h] at b
  simp [tag,b,Star.unitVec,vecMulVec,h]

def emit (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) := do
  let u ← unit K r
  let v ← delta s z r R
  test s (fun _ => Pulse.join u v) (fun _ => Pulse.join v u)

theorem emit_ok (s : Bool) (z : State a K) (r : Fin a) (R : Fin a → Value K) :
    (emit s z r R).Ensures (· = tag s z r R) (16+a*35) := by
  obtain ⟨j,b⟩ := unit_ok K r
  obtain ⟨g,c⟩ := delta_ok s z r R
  simp only [emit,Pulse.Ensures,bind_time,bind_val,j,g,test_val,test_time,Pulse.join,ite_self,tag]
  exact ⟨trivial,by omega⟩

end Write

end
end FastLDMI.TS2
