import WLMI.SetupHeight.ThreadLogic
import WLMI.Extension.ThreadPair

/-! # Soundness of the structural machine laws at the real parameter substitution -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.BodyHeight WLMI.PivotBits.TraceCheck WLMI.Model
open Twin (tree Link Instruction)
variable {K X Y : Type} [Field K] [DecidableEq K] {k t : ℕ}

structure Runtime (K : Type) [Field K] [DecidableEq K] where
  D : Type
  s : Param ℚ K D
  z : D
  U : ℕ
  link : Link K K
  data : Link D D
  gates : Instruction → Twin.Tree
  spec : s.Spec U z
  realizes : Matches s gates
  paired : Twin.Records.WLMI.Model.Param (Twin.base (@Eq ℚ)) link data s s
  plain_gates : ∀ o, light o = true → plain (gates o) = true
  plain_atom : ∀ o, ordinary o = true → gates o = .seq (.atom .snd) (.atom o)

namespace Runtime

variable (R : Runtime K)
abbrev load := R.data.repr (K:=ℚ) R.z
abbrev result := value R.gates R.U R.load

theorem actual (c : Cmd K X Y) (x : V) :
    safe R.gates R.U R.load k (tree c) x ↔
    OK k (tree (Cmd.thread R.s R.U c)) (.prod R.load x) := by
  rw [tree_thread R.realizes]
  rfl

theorem result_run {I : Link X X} {J : Link Y Y} {c : Cmd K X Y}
    (h : Twin.Program R.link I J c c) (x : X) :
    R.result (tree c) (I.repr x) = J.repr (c.run x).1 := by
  have hv := congrArg Prod.fst (Cmd.thread_run R.spec c x)
  rw [Cmd.wrap_run] at hv
  change ((Cmd.thread R.s R.U c).run (R.z,x)).1 = (c.run x).1 at hv
  unfold result value out
  rw [← tree_thread R.realizes,erase_observe]
  have he := congrArg Prod.fst ((h.thread R.paired R.U).erased (R.z,x))
  exact he.trans (congrArg J.repr hv)

theorem repr {f : X → Y} {p : Build K f t} {I : Link X X} {J : Link Y Y}
    (h : Twin.Program R.link I J p.program p.program) (x : X) :
    R.result (tree p.program) (I.repr x) = J.repr (f x) :=
  (R.result_run h x).trans (congrArg J.repr (p.spec x).1)

/-- An arbitrary handle may be fed to a constant program, including a lookup
whose branch is unreachable on well typed inputs. -/
def arbitrary (v : V) : Link Unit Unit := by
  classical
  exact ⟨Eq,fun {T} _ => if h : ℚ = T then cast (congrArg Twin.Value h) v else .unit⟩

theorem arbitrary_eq (v : V) : (arbitrary v).repr (K:=ℚ) () = v := by
  simp [arbitrary]

theorem zero (v : V) : R.result (.atom .kzero) v = R.link.repr 0 := by
  rw [← arbitrary_eq v]
  exact R.result_run (I:=arbitrary v) (J:=R.link)
    (c:=Cmd.atom .kzero) (.atom .kzero) ()

theorem one (v : V) : R.result (.atom .kone) v = R.link.repr 1 := by
  rw [← arbitrary_eq v]
  exact R.result_run (I:=arbitrary v) (J:=R.link)
    (c:=Cmd.atom .kone) (.atom .kone) ()

theorem add (x y : K) :
    R.result (.atom .kadd) (.prod (R.link.repr x) (R.link.repr y)) = R.link.repr (x+y) :=
  R.result_run (I:=Twin.pair R.link R.link) (J:=R.link)
    (c:=Cmd.atom .kadd) (.atom .kadd) (x,y)

theorem sub (x y : K) :
    R.result (.atom .ksub) (.prod (R.link.repr x) (R.link.repr y)) = R.link.repr (x-y) :=
  R.result_run (I:=Twin.pair R.link R.link) (J:=R.link)
    (c:=Cmd.atom .ksub) (.atom .ksub) (x,y)

theorem atom {o : Instruction} {v : V} (ho : ordinary o = true) :
    R.result (.atom o) v = o.apply v := by
  rw [result,value_atom,R.plain_atom _ ho,out_seq,out_atom,out_atom]
  rfl

end Runtime
end WLMI.ThreadBits
end
