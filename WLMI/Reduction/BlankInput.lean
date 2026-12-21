import WLMI.Trials.WrapSolver

/-! # No rows or no columns -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Tall
open Function Finset Model Model.Build Gauss
variable {K : Type} [Field K] {r n m b a v t d u : ℕ}

open WLMI.Uniform LV

def blank (r n : ℕ) := finish (vacant r n) (vacant r n)

theorem blank_correct (h : r = 0 ∨ n = 0) (x : Input K r n) :
    Correct x (blank r n) := by
  have e (A : Tab K r n) : Basic A (vacant r n) := fun _ _ h => by cases h
  have hc : Common x.1 x.2.1 (picked (vacant r n)) :=
    ⟨(e _).indep,(e _).indep⟩
  have hf (s : Finset (Fin n)) (hs : Common x.1 x.2.1 s) : s = ∅ := by
    have ha : #s ≤ n := by simpa using card_le_univ s
    have := hs.1.card_le
    exact card_eq_zero.mp (by omega)
  have hl : Largest x.1 x.2.1 x.2.2 (picked (vacant r n)) :=
    ⟨⟨hc,fun s hs _ => by rw [hf _ hs,hf _ hc]⟩,fun s hs => by rw [hf _ hs,hf _ hc]⟩
  have hw : FreeBest x.1 x.2.1 x.2.2 (picked (vacant r n)) :=
    ⟨hc, fun s hs => by rw [hf _ hs,hf _ hc]⟩
  exact ⟨finish_basis (e x.1) hl,hl,hw⟩

variable [DecidableEq K]

def blankCode : Build K (fun _ : Input K r n => blank r n) (200*(r+1)) :=
  ((pair vacantCode vacantCode).seq finishCode).limit (by omega)

def emptyRun (K : Type) [Field K] [DecidableEq K] (r n : ℕ) : Solver K r n Unit :=
  ⟨.empty,.seq (.atom .fst) blankCode.program⟩

mirror_code WLMI.Tall.blankCode
mirror_code WLMI.Tall.emptyRun

theorem trivial_input (h : r = 0 ∨ n = 0) :
    Implements (Twin.code (emptyRun ℚ r n)) r n (300*(r+1)) (300*(r+1)) := by
  apply realize (fun o => bundle (emptyRun o.El r n)) (by together [])
  intro K _ _ x
  have ht (w : Unit) : ((emptyRun K r n).run x w).2 ≤ 300*(r+1) := by
    have := (blankCode.spec x).2
    simp only [emptyRun,Program.run,Cmd.run,addCost,Source.cost,Atom.ticks]
    omega
  have he := (emptyRun K r n).mean_le (x:=x) (t:=300*(r+1))
    (by simpa using ht ())
  refine Checked.of_run (p:=emptyRun K r n) (x:=x) ⟨?_,he⟩
  intro w
  refine ⟨_,_,rfl,?_,ht w⟩
  simpa only [emptyRun,Program.run,Cmd.run,addCost,(blankCode.spec x).1] using blank_correct h x

end WLMI.Tall
