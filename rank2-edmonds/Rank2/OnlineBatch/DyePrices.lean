import Rank2.OnlineBatch.DyeOwner
import Rank2.Large.Colour

/-! Decode the frozen prices before a phase and the updated labels after it.
Both are materialized as dictionaries, with no update chains. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

@[noinline, nospecialize] def readPrices (o : OwnerMap n I E) (d : ℕ)
    (hc : charge n I E ≤ c := by decide) :
    EC (Paint.readPrices o.view d) c (fee (Slot n I)+1) := by
  unfold charge at hc
  have h : fee (Slot n I) = 1+fee I+1 := rfl
  refine EC.tab (a:=limit (Fintype.card (Slot n I))+0+1) (fun j => ?_) (by omega)
  refine o.useAt (p:=fun opt =>
    match opt with
    | none => Code.number (A:=Table E Index) d
    | some y => .atIdx .arg y) (c:=c) (a:=0) j ?_
  rintro (_|x)
  · exact EC.number d (by omega)
  exact EC.atIdx EC.arg x (by omega)

@[noinline, nospecialize] def prices (o : OwnerMap n I E) (l : Reader E ℕ) (d : ℕ)
    (hc : charge n I E ≤ c := by decide) :
    EF' (Paint.prices (W:=W) o.view l.view d) (Slots.view id) c (3*fee I+fee E+22) := by
  have h := hc
  unfold charge at h
  have hs : fee (Slot n I)=1+fee I+1 := rfl
  let y := EF.readLabels (Slot n I) (d+1) (c:=c) (by omega)
  let a := EC.tab (A:=W) (p:=fun i => Code.number (l.view i))
    (fun i => price l i (c:=c) (by omega)) (by omega)

  exact (y.runOn (a.seq (readPrices o d hc))).mono le_rfl (by omega)

@[noinline, nospecialize] def relabel (l : Reader E ℕ) (D : Finset E) (d : ℕ)
    (hc : 2*limit (Fintype.card E)+2*fee E+24 ≤ c := by decide) :
    EF' (Paint.relabel (W:=W) l.view D d) (Slots.view id) c (4*fee E+16) := by
  let y := EF.readLabels E (d+1) (c:=c) (by omega)
  let a := EC.buildSet (A:=W) D (c:=c) (by omega)
  let b : EC (Code.tab (A:=PutMask.Map E) fun i => Code.cond (.atIdx .arg i)
      (.number (l.view i)) (.plus (.number (l.view i)) (.number 1))) c (fee E+1) := by
    exact EC.tab (a:=0) (fun i => EC.cond (EC.atIdx EC.arg i (by omega))
      (fun _ => price l i (by omega))
      (fun _ => EC.plus (price l i (by omega)) (EC.number 1 (by omega)) (by omega))
      (by omega)) (by omega)
  exact (y.runOn (a.seq b)).mono le_rfl (by omega)

end Rank2.Online.Batch.Dye
