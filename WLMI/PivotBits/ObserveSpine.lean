import WLMI.PivotBits.ObserveLoop

/-! # Arbitrary support answers in the single-store search -/
noncomputable section
namespace WLMI.PivotBits.Near
open WLMI.Model WLMI.Delay WLMI.Spine
variable {K : Type} [Field K] [DecidableEq K] {r n h l : ℕ}
    (J : Spine.Kit K n h) (M : Spine.Motor K n r h l) (L T : ℕ)

def read (s : Spine.Cache J r l) := s.1.1.1

theorem spine_dispatch (x : Arguments J r l) :
    let p := (dispatch J L T M).run x
    Advance (read J x.1.2.1)
      (view (fun s : Job J r l => read J s.1) (read (r:=r) (l:=l) J) p.1) p.2 := by
  rcases x with ⟨x,g | (u | (y | s))⟩
  · cases g <;> simp only [dispatch,Cmd.run,addCost,((gotoCode J).spec _).1] <;>
      exact Advance.refl _ _
  · simp only [dispatch,Cmd.run,addCost,((missCode J).spec _).1]
    exact Advance.refl _ _
  · simp only [dispatch,Cmd.run,addCost,((skipCode J).spec _).1]
    exact Advance.refl _ _
  · simp only [dispatch,Cmd.run,addCost,((extract J).spec _).1]
    have hl (a b c d e f g : ℕ) : b ≤ a + (c + (d + (e+b + f + 1 + g))) := by omega
    exact (single J M (x.1,s,x.2.1) L T).mono (hl ..)

theorem spine_step (x : StepIn J r l) :
    let p := (stepCode J L T M).run x
    Advance (read J x.2.1)
      (view (fun s : Job J r l => read J s.1) (read (r:=r) (l:=l) J) p.1) p.2 :=
  preprocess (askCode J L) (dispatch J L T M) (fun u => read J u.2.1)
    (view (fun s : Job J r l => read J s.1) (read (r:=r) (l:=l) J)) x
    (spine_dispatch J M L T _)

theorem spine_phase (x : InitIn K n r l) :
    let p := (phase J T M).run x
    Advance x.2.1.1 p.1.1 p.2 :=
  indexed (steps n) (initCode J (bound n)) (stepCode J (bound n) T M)
    (.seq (.atom .snd) (.atom .fst)) (unpackCode J)
    (fun s : Job J r l => read J s.1) (read (r:=r) (l:=l) J)
    (fun u => u.1.1) (fun u : Card K n => u.1)
    (fun _ => rfl) (spine_step J M (bound n) T) (fun _ => rfl) (fun _ => rfl) x

end WLMI.PivotBits.Near
