import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Couple
import Rank2.OnlineBatch.ReadBoard

/-! Apply changes to the request table. Every bank uses two read-only
views of the old and new table and an independently updated mask. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

@[macro_inline] def roll (e : ProgramEC P k) (t t' : Queries m I B) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.History.roll P t.logical t'.logical x.logical) Files.logical c (fee B+37) := by
  unfold overhead at hc
  let a := k+2*fee J+fee I+80
  let u := bankRoll (e.right.mono (show k ≤ a by unfold a;omega) le_rfl)
    t.rows t'.rows x.marks (by change 2*fee J+3+64 ≤ a;unfold a;omega)
  let v := Rank2.Online.Batch.roll (e.levels.product.mono (show k ≤ a by unfold a;omega) le_rfl)
    t.registers t'.registers x.masks e.nonempty
    (by change 2*3+(3+(fee I+3+1)+1)+64 ≤ a;unfold a;omega)
  have hf : fee (AddrSet (Line m) I) = 3+(fee I+3+1)+1 := rfl
  have hl : fee (Line m)=3 := rfl
  refine EF'.mono (a:=fee B+12+1+24) ?_ le_rfl (by omega)
  rw [Trial.History.roll]
  exact EF'.couple (a:=fee B+12) (b:=1) (u.mono (show _ ≤ c by unfold bankFee a;omega) le_rfl)
    (v.mono (show _ ≤ c by unfold layerFee bankFee a;omega) le_rfl)
    Files.mk (fun _ _ => rfl)

@[macro_inline] def readRollRaw (e : ProgramEC P k) (t t' : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.History.readRoll P t.logical t'.logical x.logical)
      Files.logical c (5*fee B+51) := by
  have hr : limit m+3*fee I+2*fee B+64 ≤ c := by unfold overhead at hc;omega
  rw [Trial.History.readRoll]
  exact (EF'.bind (e.requests t hr) (fun a => EF'.bind (e.requests t' hr)
    (fun b => e.roll a b x hc))).mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def readRollExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (t t' : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.History.Tape m s q I J B) K) :=
  (readRollRaw e t t' x hc).run height data

@[noinline, nospecialize] def readRollJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (t t' : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c) :
    EF' (Trial.History.readRoll guarded.spec t.logical t'.logical x.logical)
      Files.logical c (5*fee B+51) :=
  { run := fun height data => readRollExec guarded e t t' x hc height data
    ok := (readRollRaw e t t' x hc).ok
    same := (readRollRaw e t t' x hc).same }

@[macro_inline] def readRoll (e : ProgramEC P k) (t t' : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.History.readRoll P t.logical t'.logical x.logical)
      Files.logical c (5*fee B+51) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.History.readRoll g t.logical t'.logical x.logical)
      Files.logical c (5*fee B+51))
    (fun g e => readRollJob g e t t' x hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
