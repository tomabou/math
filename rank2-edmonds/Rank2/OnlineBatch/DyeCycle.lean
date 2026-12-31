import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.DyeAttempt
import Rank2.OnlineBatch.DyePrices
import Rank2.Large.Colour

/-! One price phase. The first label array pays for producing the ordered
list of all roots, including the unsuccessful attempts. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

variable {u : Engine n I E s}

omit [Address E] [Listing E] [DecidableEq E] [Numbered E] in
theorem prices_paid (o : Owner n I E) (l : E → ℕ) (d : ℕ) :
    Toll (Paint.prices (W:=W) o l d) (Fintype.card E) := by
  let r := EF.readLabels (Slot n I) (d+1)
    (c:=2*fee (Slot n I)+12) (by omega)
  rw [Paint.prices]
  have hr : AtLeast (Code.seq (.tab (A:=W) (fun y => .number (l y)))
      (Paint.readPrices o d)) (Fintype.card E+0) :=
    AtLeast.seq (AtLeast.tab _) (AtLeast.none _)
  intro K _ _ h x
  exact Toll.runOn (p:=Flow.readLabels (Slot n I) (d+1)) (m:=Fintype.card E+0) (n:=0)
    r.passes (fun z t => hr z t) h x

omit [Listing E] in
theorem cycle_paid (u : Engine n I E s) (S : Finset E) (d : ℕ)
    (l : E → ℕ) (o : Owner n I E) (r : ℕ) :
    AtLeast (Paint.cycle u S d l o r).finish (Fintype.card E) := by
  rw [Paint.cycle]
  exact Toll.prefix (prices_paid _ _ _)

abbrev Register (n : ℕ) (I E : Type) [Fintype I] [Fintype E] :=
  Reader E ℕ × OwnerMap n I E × ℕ

def register (v : Register n I E) : Paint.Log n I E := (v.1.view,v.2.1.view,v.2.2)

@[macro_inline] def cycleRaw (e : EC u k 0) (S : Finset E) (d : ℕ) (l : Reader E ℕ)
    (o : OwnerMap n I E) (r : ℕ) (hc : k+4*charge n I E ≤ c := by decide) :
    EF' (Paint.cycle u S d l.view o.view r) register c (3*fee I+6*fee E+43) := by
  have h := hc
  unfold charge at h
  refine EF'.mono (c:=c-fee E+fee E) (a:=3*fee I+5*fee E+42+fee E+1)
    ?_ (by omega) (by omega)
  refine EF'.preparePaid (n:=Fintype.card E) (d:=fee E) (i:=ordered (Finset.univ : Finset E))
    Listing.make Listing.order listing_fee Listing.peak ?_ (cycle_paid _ _ _ _ _ _)
  intro L hL
  rw [Paint.cycle,← hL]
  refine EF'.mono (a:=3*fee I+fee E+22+(1+(4*fee E+16+1)+1)+1)
    ?_ le_rfl (by omega)
  refine EF'.bind (a:=3*fee I+fee E+22) (b:=1+(4*fee E+16+1)+1)
    (prices o l d (by unfold charge;omega)) ?_
  intro p
  refine EF'.bind (a:=1) (b:=4*fee E+16+1)
    (sweep e S l d (Reader.fromSlots p) L ∅ o r (by unfold charge;omega)) ?_
  intro t
  exact (relabel l t.1 d (c:=c-fee E) (by omega)).map
    (out:=register) (f:=fun l' => (l',t.2.1.view,t.2.2))
      (fun l' => (Reader.fromSlots l',t.2)) (fun _ => rfl)

set_option maxHeartbeats 215000 in
@[noinline, nospecialize] def cycleExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (d : ℕ) (l : Reader E ℕ)
    (o : OwnerMap n I E) (r : ℕ) (hc : k+4*charge n I E ≤ c)
    (height : K → ℕ) (data : Storage (Paint.Book n I E s) K) :=
  (cycleRaw e S d l o r hc).run height data

@[noinline, nospecialize] def cycleJob (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (d : ℕ) (l : Reader E ℕ)
    (o : OwnerMap n I E) (r : ℕ) (hc : k+4*charge n I E ≤ c) :
    EF' (Paint.cycle guarded.spec S d l.view o.view r) register c (3*fee I+6*fee E+43) :=
  { run := fun height data => cycleExec guarded e S d l o r hc height data
    ok := (cycleRaw e S d l o r hc).ok
    same := (cycleRaw e S d l o r hc).same }

@[macro_inline] def cycle (e : EC u k 0) (S : Finset E) (d : ℕ) (l : Reader E ℕ)
    (o : OwnerMap n I E) (r : ℕ) (hc : k+4*charge n I E ≤ c := by decide) :
    EF' (Paint.cycle u S d l.view o.view r) register c (3*fee I+6*fee E+43) :=
  Guard.call (P:=fun g : Engine n I E s =>
      EC g k 0 → EF' (Paint.cycle g S d l.view o.view r) register c (3*fee I+6*fee E+43))
    (fun g e => cycleJob g e S d l o r hc)
    (u) e

end Rank2.Online.Batch.Dye
