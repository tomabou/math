import WLMI.ThreadBits.SurveyLinks

/-! # Asymmetric program certificates on both concrete evaluators -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}

open BodyHeight History

def RunsPair (C : Machine K) : Prop :=
  ∀ {X X' Y Y' : Type} {I : Link X X'} {J : Link Y Y'} {p : Cmd K X Y} {q : Cmd K X' Y'},
    Program C.link I J p q → ∀ x, C.out (tree p) (I.repr x) = J.repr (p.run x).1

theorem nativeRunsPair : RunsPair nativeMachine := by
  intro X X' Y Y' I J c d h u
  change out (tree c) (I.repr u) = _
  rw [out,erase_observe,h.erased]
  rfl

theorem checkedRunsPair {R : Runtime K} (H : Checks R) : RunsPair H.machine := by
  intro X X' Y Y' I J c d h u
  have hv := congrArg Prod.fst (Cmd.thread_run R.spec c u)
  rw [Cmd.wrap_run] at hv
  change ((Cmd.thread R.s R.U c).run (R.z,u)).1 = (c.run u).1 at hv
  change R.result (tree c) (I.repr u) = _
  unfold Runtime.result value out
  rw [← tree_thread R.realizes,erase_observe]
  have he := congrArg Prod.fst ((h.thread R.paired R.U).erased (R.z,u))
  exact he.trans (congrArg J.repr hv)

theorem RunsPair.out (R : RunsPair C) (h : Program (shadow C) I J p q) (x : X) :
    C.out (tree p) ((convert C I).repr x) = (convert C J).repr (p.run x).1 :=
  R (convert_program h) x

end WLMI.ThreadBits.Scanning
