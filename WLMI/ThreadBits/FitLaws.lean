import WLMI.ThreadBits.Laws
import WLMI.ThreadBits.ProposeDense
import WLMI.ThreadBits.BufferPlain
import WLMI.ColorHeight.OrderPlain

/-! # Values of optional dispatch and table formation on erased inputs -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight
open Twin (tree Value Instruction)
variable {K : Type} [Field K] [DecidableEq K]

structure LiftValues (eval : Twin.Tree → V → V) : Prop where
  option : ∀ a b c x, eval (.option a b c) x =
    (eval a x).maybe.elim (eval b x) (fun y => eval c (.prod x y))
  table : ∀ n a x, eval (.table n a) x =
    .array (fun i : Fin n => eval a (.prod x (.nat i.val)))

abbrev FitLaws (C : Machine K) := LiftValues C.out

theorem optional_result (a b c : Twin.Tree) (x : V) :
    out (.option a b c) x =
      (out a x).maybe.elim (out b x) (fun y => out c (.prod x y)) := by
  unfold out
  rw [observe,result_bind,out_delay]
  cases (observe a x).erase.eval.1.maybe <;> rfl

theorem array_result (n : ℕ) (a : Twin.Tree) (x : V) :
    out (.table n a) x = .array (fun i : Fin n => out a (.prod x (.nat i.val))) := by
  unfold out
  rw [observe,result_bind,Journal.erase_fill,Model.Log.eval_fill]
  rfl

theorem nativeFitLaws : FitLaws nativeMachine :=
  ⟨optional_result,array_result⟩

theorem swap_result (a : Twin.Tree) (z x y : V) :
    out (reorder a) (.prod (.prod z x) y) = out a (.prod z (.prod x y)) := by
  rw [reorder,out_seq,shuffle,out_pair,out_pair,out_seq,out_seq,out_atom,out_atom,out_atom,out_atom]
  rfl

theorem optional_value (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (a b c : Twin.Tree) (x : V) :
    value g U z (.option a b c) x =
    (value g U z a x).maybe.elim (value g U z b x) (fun y => value g U z c (.prod x y)) := by
  simp only [value,compile,delay_out,optional_result,wrap,swap_result]

theorem table_value (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (n : ℕ) (a : Twin.Tree) (x : V) :
    value g U z (.table n a) x =
    .array (fun i : Fin n => value g U z a (.prod x (.nat i.val))) := by
  simp only [value,compile,delay_out,array_result,feed,wrap,swap_result]

theorem lift_values (g : Instruction → Twin.Tree) (U : ℕ) (z : V) : LiftValues (value g U z) :=
  ⟨optional_value g U z,table_value g U z⟩

theorem Checks.fitLaws {R : Runtime K} (H : Checks R) : FitLaws H.machine :=
  lift_values R.gates R.U R.load

end WLMI.ThreadBits
