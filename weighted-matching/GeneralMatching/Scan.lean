import GeneralMatching.Schedule

/-! The decomposition of the charge is an equality about the command interpreter. -/
namespace GM.Schedule
open WM.Machine WM.Machine.Code
open Coins
noncomputable section

variable {X σ : Type} (K : Kernel X σ)
abbrev Acc (X σ : Type) := Status X × σ

def beginAt (i : Input) (s : σ) : Acc X σ := (first i.1 (K.init i s).1, (K.init i s).2)

/-- Expression under runScan when Cmd.run is unfolded. The two additions
of three account for sequencing and for the scan's call, respectively. -/
def stepRun (i : Input) (x : Acc X σ) (r : Row) : Run (Acc X σ) :=
  let u := (P.body K).run (i,x.1,r) x.2
  ⟨u.val, 12 + u.time + 3 + 3⟩

def finishTime (i : Input) (x : Acc X σ) := K.endCode.time (i,x.1.2) x.2

theorem step_value (i : Input) (x : Acc X σ) (r : Row) :
    (stepRun K i x r).val = body K (i,x.1,r) x.2 := Cmd.value (P.body K) _ _

theorem step_time (i : Input) (x : Acc X σ) (r : Row) :
    (stepRun K i x r).time = (P.body K).time (i,x.1,r) x.2 + 18 := by
  simp only [stepRun,Cmd.time]; omega

theorem scan_value (i : Input) (l : Tape) (s : σ) :
    (runScan (stepRun K i) l (beginAt K i s)).val = loop K (i,l) s :=
  runScan_val _ _ (step_value K i) l _

theorem scan_time (i : Input) (l : Tape) (s : σ) :
    (P.loop K).time (i,l) s =
      K.startCode.time i s + (runScan (stepRun K i) l (beginAt K i s)).time + 39 := by
  rw [P.loop,Cmd.time_bind,Cmd.time_onInput]
  change 3 + K.startCode.time i s + 4 +
    (5 + 21 + (runScan (stepRun K i) l (beginAt K i s)).time + 2) + 4 = _
  omega

theorem program_time (i : Input) (l : Tape) (s : σ) :
    let y := runScan (stepRun K i) l (beginAt K i s)
    (P.program K).time (i,l) s =
      K.startCode.time i s + y.time + finishTime K i y.val + 58 := by
  dsimp only
  rw [P.program,Cmd.time_bind,Cmd.time_onInput,scan_time,scan_value,finishTime]
  mirror_time; omega

theorem program_value (i : Input) (l : Tape) (s : σ) :
    let y := (runScan (stepRun K i) l (beginAt K i s)).val
    ((P.program K).run (i,l) s).val = K.finish (i,y.1.2) y.2 := by
  dsimp only
  rw [Cmd.value,scan_value]; rfl

end
end GM.Schedule
