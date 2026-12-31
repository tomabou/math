import Rank2.OnlineBatch.DyeDfs
import Rank2.OnlineBatch.ReadBits
import Rank2.Large.Colour

/-! Owner scans and replacement of all affected slots in a path.
The decoded map uses the same single dictionary over all slots. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

@[noinline, nospecialize] def screen (S D : Finset E) (o : OwnerMap n I E) (x : E)
    (hc : charge n I E ≤ c := by decide) :
    EF (Paint.screen (W:=W) S D o.view x) c 0 := by
  unfold charge at hc
  have hs : fee (Slot n I)=1+fee I+1 := rfl
  rw [Paint.screen]
  refine EF'.test (b:=1+fee (Slot n I)+1+1+1) (d:=1)
    ((EC.setup S D (by omega)).seq (EC.omitted x (by omega))) ?_
    (fun _ => EF.ret false) (by omega)
  intro _
  refine EF'.bind (view:=id) (a:=1+fee (Slot n I)+1) (b:=1) ?_
    (fun y : Option (Slot n I) => record (c:=c) y y.isNone (by omega))
  refine EF.scanAll (a:=limit (Fintype.card (Slot n I))+0+1) ?_ (by omega)
  exact fun j => o.useAt (p:=fun y => eqCode (.number (Numbered.serial y))
    (.number (Numbered.serial (some x)))) (a:=0) j
      (fun _ => equal (EC.number _ (by omega)) (EC.number _ (by omega)) (by omega))

@[noinline, nospecialize] def roster (o : OwnerMap n I E)
    (hc : charge n I E ≤ c := by decide) :
    EC (Paint.roster (W:=W) o.view) c (fee (Slot n I)+1) := by
  unfold charge at hc
  have hs : fee (Slot n I)=1+fee I+1 := rfl
  exact EC.tab (a:=limit (Fintype.card (Slot n I))+0+1)
    (fun j => o.useAt (p:=fun y => Code.number (Numbered.serial y))
      j (fun _ => EC.number _ (by omega))) (by omega)

@[noinline, nospecialize] def change (r : Route n I E) (hc : 4 ≤ c := by decide) :
    EC (Paint.change r) c 1 := by
  refine descendList (P:=fun v => EC (Paint.change v) c 1) (fun _ => EC.arg)
    (fun b v next => ?_) r
  rcases b with ⟨x,j⟩
  rw [Paint.change]
  refine EC.visit (c:=c-1) (a:=0)
    (EC.write EC.arg (EC.addr _ (by omega)) (EC.number _ (by omega)) (by omega))
    next ?_ (by omega)
  intro K _ _ h u
  simp only [Code.run,Run.bind,Run.step]
  omega

@[noinline, nospecialize] def exchange (o : OwnerMap n I E) (r : Route n I E)
    (hc : charge n I E ≤ c := by decide) :
    EF' (Paint.exchange (W:=W) o.view r) Reader.view c (3*fee I+21) := by
  have h := hc
  unfold charge at h
  have hs : fee (Slot n I)=1+fee I+1 := rfl
  let y := EF.readLabels (Slot n I) (Flow.digits (Numbered.size E)) (c:=c) (by omega)
  let z := y.runOn ((roster (W:=W) o hc).seq (change r (by omega)))
  let t := z.map (out:=Reader.view) (f:=fun a j => Numbered.name E (a j))
    (fun a => Reader.projected a (Numbered.name E)) (fun _ => rfl)
  rw [Paint.exchange,← Numbered.size_card]
  exact t.mono le_rfl (by omega)

end Rank2.Online.Batch.Dye
