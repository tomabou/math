import Rank2.OnlineBatch.DyeOwner
import Rank2.Large.Colour

/-! Choose the band by a scan and decode the retained subsets for every
color. The resulting table may be shared between all subsequent scans. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

abbrev Bands (n : ℕ) (E : Type) :=
  Reader (Fin n) (Finset E) × Finset E

def bands (x : Bands n E) : Masks n E := (x.1.view,x.2)

@[macro_inline] def bit (l : Reader E ℕ) (i : ℕ) (x : E)
    (hc : limit (Fintype.card E)+4 ≤ c := by decide) :
    EC (Paint.layerBit l.view i x) c 0 :=
  EC.cond (EC.atIdx EC.arg x (by omega))
    (fun _ => EC.le (price l x (by omega)) (EC.number i (by omega)) (by omega))
    (fun _ => EC.flag false (by omega)) (by omega)

@[noinline, nospecialize] def band (l : Reader E ℕ) (η i : ℕ)
    (hc : limit (Fintype.card E)+fee E+8 ≤ c := by decide) :
    EC (Paint.bandCode l.view η i) c 0 := by
  rw [Paint.bandCode]
  refine EC.le (a:=0+fee E+1) (b:=0) ?_ (EC.number _ (by omega)) (by omega)
  refine EC.countAll (a:=0) ?_ (by omega)
  exact fun x => EC.cond (bit l (i+1) x (by omega)) (fun _ =>
    EC.cond (bit l i x (by omega)) (fun _ => EC.flag false (by omega))
      (fun _ => EC.flag true (by omega)) (by omega))
      (fun _ => EC.flag false (by omega)) (by omega)

@[noinline, nospecialize] def owned (o : OwnerMap n I E) (i : Fin n)
    (hc : charge n I E ≤ c := by decide) :
    EF (Paint.owned (W:=W) o.view i) c (2+fee E+1) := by
  unfold charge at hc
  rw [Paint.owned,Paint.collected]
  refine EF.collectSet (a:=limit (Fintype.card (Slot n I))+0+1+1+fee I+1)
    (fun x => ?_) (by omega)
  refine EC.anyAll (a:=limit (Fintype.card (Slot n I))+0+1) ?_ (by omega)
  exact fun j => o.useAt (p:=fun y => eqCode (.number (Numbered.serial y))
    (.number (Numbered.serial (some x)))) (a:=0) (i,j)
      (fun _ => equal (EC.number _ (by omega)) (EC.number _ (by omega)) (by omega))

@[noinline, nospecialize] def emit (l : Reader E ℕ) (i : ℕ) (o : OwnerMap n I E)
    (hc : charge n I E+8 ≤ c := by decide) :
    EF' (Paint.emit l.view i o.view) bands c (fee E+12) := by
  have h := hc
  unfold charge at h
  have ht : fee (Fin n)=1 := rfl
  let y := EF.collectSet (p:=Paint.layerBit l.view i) (c:=c) (a:=0)
    (fun x => bit l i x (by omega)) (by omega)
  let z := EF.everyConst (p:=Paint.owned (W:=PutMask.Map E) o.view)
    (c:=c) (a:=2+fee E+1) ∅ (fun j => owned o j (by omega)) (by omega)
  let a := y.bind (out:=bands)
    (f:=fun S => (Flow.everyAll (Paint.owned o.view) (fun _ => ∅)).map (·,S))
    (fun S => z.map (out:=bands) (f:=(·,S))
      (fun t => (Reader.fromSlots t,S)) (fun _ => rfl))
  exact a.mono le_rfl (by omega)

@[noinline, nospecialize] def pick (S : Finset E) (l : Reader E ℕ) (o : OwnerMap n I E)
    (t η : ℕ) (hc : charge n I E+8 ≤ c := by decide) :
    EF' (Paint.pick (W:=W) S l.view o.view t η) bands c (2*fee E+25) := by
  have h := hc
  unfold charge at h
  have ht : fee (Fin t)=1 := rfl
  let y := EF.scanAll (p:=fun j : Fin t => bandCode l.view η j.val) (a:=0)
    (c:=c) (fun j => band l η j.val (by omega)) (by omega)
  let z := y.bind (out:=bands)
    (f:=fun it => Paint.emit l.view (it.elim 0 (fun j => j.val)) o.view)
    (fun it => emit l (it.elim 0 (fun j => j.val)) o hc)
  exact (z.runOn (EC.buildSet S (by omega))).mono le_rfl (by omega)

end Rank2.Online.Batch.Dye
