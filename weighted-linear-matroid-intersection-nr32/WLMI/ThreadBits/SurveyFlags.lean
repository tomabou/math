import WLMI.ThreadBits.SurveyRed
import WLMI.ColorHeight.FarPlain

/-! # The red and blue visibility tests -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}

variable {F : MM.Family a a a (a+a+d)} {Q : Copanel.Select K n r t} {T : Kit K n r u}

theorem flags (ht : Wide.Returning C F T) (hq : Select C F Q)
    (A : Pack K n r) (h : Table C.g A.1 b) (g : Table C.g A.2.1 b) :
    C.safe (redPrice C F r b) (tree (Survey.flagsCode Q T).program)
      ((Wide.pack C n r).repr A) := by
  let Y := Normalize.minor A.2.1 (Copanel.redPanel Q A).1
  apply C.seq _ (C.free rfl)
  apply Runs.use (.prod (C.matrix A.1) (C.matrix Y))
  · apply Runs.pair (Inverse.left C _ _)
    apply Runs.seq (y:=.prod (C.matrix A.2.1) ((Wide.positions n r).repr (Copanel.redPanel Q A).1))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C; rfl
      · apply Runs.seq
        · exact ⟨redCode ht hq A g,C.repr (p:=Copanel.redCode Q T)
            (Twin.Proofs.WLMI.Copanel.redCode C.link Q Q hq.mirror T T ht.mirror) A⟩
        · exact Inverse.left C _ _
    · exact ⟨C.free rfl,C.repr (p:=Normalize.minorCode)
        (Twin.Proofs.WLMI.Normalize.minorCode C.link) (A.2.1,(Copanel.redPanel Q A).1)⟩
  · exact C.mono (ht.one.front _ Y h) (le_max_right ..)

theorem visible (ht : Wide.Returning C F T) (hq : Select C F Q)
    (A : Pack K n r) (h : Table C.g A.1 b) (g : Table C.g A.2.1 b) :
    C.safe (redPrice C F r b) (tree (Survey.visibleCode Q T).program)
      ((Wide.pack C n r).repr A) := by
  apply C.seq _ (C.free rfl)
  apply C.pair (flags ht hq A h g)
  apply Runs.use ((Wide.pack C n r).repr (K:=ℚ) (Survey.swap A))
  · exact ⟨C.free rfl,C.repr (p:=Survey.swapCode)
      (Twin.Proofs.WLMI.Survey.swapCode C.link) A⟩
  · exact flags ht hq (Survey.swap A) g.transpose h.transpose

theorem polish (ht : Wide.Returning C F T) (hq : Select C F Q)
    (A : Pack K n r) (h : Table C.g A.1 b) (g : Table C.g A.2.1 b) (x : History.V) :
    C.safe (redPrice C F r b) (tree (Survey.polishCode Q T).program)
      (.prod ((Wide.pack C n r).repr A) x) := by
  apply C.seq
  · exact C.pair (C.free rfl) (C.seq (C.free rfl) (by
      threadOut C
      exact visible ht hq A h g))
  · exact C.free (fork (cat rfl (ThreadBits.Orders.lex Q.pos)) rfl)

end WLMI.ThreadBits.Scanning
