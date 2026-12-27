import WLMI.ColorHeight.TimeEpoch
import WLMI.ColorHeight.TimeRows
import WLMI.ColorHeight.TimeBudget
import WLMI.ColorHeight.TimePortal

/-! # A uniform price bound for every sequence of portal calls -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model LV Height Height.Flow BodyHeight
open Twin (Link tree)
open WeightBits (Ext)
variable {K : Type} [Field K] [DecidableEq K]
    {k q w n d l h N j χ m t a r : ℕ} {C : Machine K}
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def firstBill (n d h l j N : ℕ) := 100+PortalTime.run n d h l j N+3+2

def passBill (n d m h l j N : ℕ) := firstBill n d h l j N + Increases.updates n m

def wholeBill (n d m h l j N : ℕ) := passBill n d m h l j N * Rounds.moves m

variable (W : Menu.Supply n d m h l χ) (G : Three.Gear n N h j)

theorem after_value (x : Rounds.Blend K n d l) (u : Bits (n+n) l) :
    out (Rounds.after W) x u =
      (x.1.1,x.1.2.1,((Menu.program W (Layer.top n (n+n))).run (Rounds.branch x u)).1) := by
  let v := (Rounds.branchCode (K:=K) (n:=n) (d:=d) (l:=l)).program.run (x,u)
  change ((Rounds.outputCode (K:=K)).program.run
    ((x,u),((Menu.program W (Layer.top n (n+n))).run v.1).1)).1 = _
  rw [(Rounds.outputCode.spec _).1]
  unfold v
  rw [(Rounds.branchCode.spec _).1]

theorem Keep.after (D : Ledger C k q w) :
    Keep C k q w (blend C n d l) (fun s => Holds s (blend C n d l))
      (fun s => Holds s (data C n d l)) (Rounds.after W) (Increases.updates n m) := by
  intro s x u hx _
  have hw : Rows s x.1.2.1 := Rows.ofArray (Args.fst hx).snd.fst
  have hv : Holds s (header n) x.2 := Args.snd hx
  let z := Rounds.branch x u
  have hh := Increases.menu W (Layer.top n (n+n)) z
  have hs := move s (Increases.updates n m)
  refine ⟨_,hs.more (Nat.le_mul_of_pos_left _ D.speed),?_⟩
  erw [after_value]
  exact data_leaves D _ (hw.more _) (jump hh hv)

theorem Keep.before (D : Ledger C k q w) :
    Keep C k q w (data C n d l) (fun s => Holds s (data C n d l))
      (fun s => Holds s (blend C n d l)) (Rounds.before G d l) (firstBill n d h l j N) :=
  ticks D (Twin.Proofs.WLMI.Rounds.before C.link G d l)
    (JetTicks.carry (JetTicks.input Rounds.openingCode (PortalTime.run_ticks G)))

theorem Keep.process (L : Laws C) (P : Pull C) (D : Ledger C k q w) :
    Keep C k q w (data C n d l) (fun s => Holds s (data C n d l))
      (fun s => Holds s (data C n d l)) (Rounds.process W G) (passBill n d m h l j N) :=
  link L P (Twin.Proofs.WLMI.Rounds.before C.link G d l) (before G D) (after W D)

theorem Keep.rounds (L : Laws C) (P : Pull C) (E : PullFalse C) (D : Ledger C k q w) :
    Keep C k q w (data C n d l) (fun s => Holds s (data C n d l))
      (fun s => Holds s (data C n d l)) (Rounds.iterate W G (Rounds.moves m))
      (wholeBill n d m h l j N) :=
  iterate L P E (Twin.Proofs.WLMI.Rounds.process C.link W G) Rounds.test
    (Twin.Proofs.WLMI.Rounds.test C.link) (process W G L P D) _

end WLMI.ThreadBits.Digits.RealTime
