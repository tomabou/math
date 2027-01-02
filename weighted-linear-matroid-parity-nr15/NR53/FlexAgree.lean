import NR53.FlexInvoice

/-! All tape semantics and all event counts are independent of entries beyond the length of a stored tape. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}
open Classical
variable {Q S : Tape F}

def Agrees (Q S : Tape F) (n : ℕ) := densify n Q = densify n S

theorem Agrees.eq (a : Agrees Q S n) (h : i < n) : Q i = S i := by
  have e := congrFun (show densify n Q = densify n S from a) i
  simpa only [densify,tab_in _ _ h] using e

theorem Agrees.values (a : Agrees Q S n) (h : i ≤ n) :
    Sweep.values Q B i = Sweep.values S B i := by
  rw [← copy_values (Q:=Q) h,show densify n Q = densify n S from a,copy_values h]

theorem Agrees.frames (a : Agrees Q S n) (h : i ≤ n) :
    Sweep.frames Q z i = Sweep.frames S z i := by
  rw [← copy_frames (Q:=Q) h,show densify n Q = densify n S from a,copy_frames h]

theorem Agrees.valid (a : Agrees Q S n) (v : Valid S z n) : Valid Q z n := by
  intro i h
  rw [a.frames h.le,a.eq h]
  exact v i h

theorem Agrees.hits (a : Agrees Q S n) (f : Command F → Prop) :
    Flex.hits Q n f = Flex.hits S n f := by
  exact sum_congr rfl fun _ e => by rw [a.eq (mem_range.mp e)]

theorem Agrees.bulks (a : Agrees Q S n) : Flex.bulks Q n = Flex.bulks S n :=
  a.hits _

end NR53.Held.Online.Flex
