import FastLDMI.Execution.Control.Sheet
import FastLDMI.Execution.Number.Correct

/-! Erasing operand annotations recovers the execution trace, including the event order. Every comparison and branch occurs at the same step. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

variable {f : A → B}

theorem erase_sheet (p : Code n f) (x : A) :
    erase (sheet p x) = (runNumber p x).events := by
  induction p with
  | atom a => rw [sheet,runNumber,erase_mark]
  | pair _ _ u v =>
    simp only [sheet,runNumber,paired,erase_join,erase_mark,u,v]
  | seq _ _ u v =>
    simp only [sheet,runNumber,compose,erase_join,erase_mark,u,v]
  | bind _ _ u v =>
    simp only [sheet,runNumber,keep,erase_join,erase_mark,u,v]
  | branch a _ _ u v w =>
    rw [sheet,runNumber]
    cases e : (runNumber a x).value <;>
      simp [erase_join,erase_mark,Evaluation.cond,e,u,v,w]
  | option a _ _ u v w =>
    rw [sheet,runNumber]
    cases e : (runNumber a x).value <;>
      simp [erase_join,erase_mark,option,e,u,v,w]
  | table _ _ h =>
    rw [sheet,runNumber]
    exact erase_cells (fun i => h (x,i))
  | mask _ _ h =>
    rw [sheet,runNumber,(numberMask_view _).2]
    exact erase_cells (fun i => h (x,i))
  | forward _ a _ u v =>
    rw [sheet,runNumber,erase_join,u,numberForward]
    exact erase_loop (fun y i => v ((x,i),y)) _
  | backward _ a _ u v =>
    rw [sheet,runNumber,erase_join,u,numberBackward]
    exact erase_loop (fun y i => v ((x,i.rev),y)) _
  | tree _ _ _ _ _ _ _ _ a b c d e f g h =>
    simp only [sheet,runNumber,numberTree,erase_join,erase_mark,a,b,c,d,e,f,g,h]

theorem sheet_length (p : Code n f) (x : A) : (sheet p x).length = p.time x := by
  rw [← (number_exact p x).2,← erase_sheet,erase,List.length_map]

def Safe (b : ℕ) (p : Prog f) (x : A) := Within b (sheet p.code x)

theorem Safe.at_event {p : Prog f} {x : A} (h : Safe b p x)
    {e : Event} {d : List ℕ} (r : (e,d) ∈ sheet p.code x) :
    e ∈ (runProg p x).events ∧ ∀ y ∈ d, y ≤ b := by
  refine ⟨?_,h _ r⟩
  rw [runProg,← erase_sheet]
  exact List.mem_map.mpr ⟨_,r,rfl⟩

end FastLDMI.Steps.Arithmetic
