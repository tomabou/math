import Rank2.OnlineBatch.IndexCode
import Rank2.OnlineBatch.Cache
import Rank2.OnlineBatch.Sets
import Rank2.Large.Colour

/-! Edge probes for bounded matroid coloring. Every lookup into a price
or ownership table is included in the bound of the enclosing probe. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

abbrev OwnerMap (n : ℕ) (I E : Type) [Fintype I] :=
  Reader (Slot n I) (Option E)
abbrev Prices (n : ℕ) (I : Type) [Fintype I] := Reader (Slot n I) ℕ

def charge (n : ℕ) (I E : Type) [Fintype I] [Fintype E]
    [Address I] [Address E] [Listing I] [Listing E] :=
  8*limit (Fintype.card (Slot n I))+8*limit (Fintype.card E)+8*(fee I+fee E)+128

@[macro_inline] def price {T : Type} [Fintype T] (p : Reader T ℕ) (j : T)
    (hc : 0<c := by decide) :
    EC (Code.number (A:=W) (p.view j)) c (limit (Fintype.card T)+0+1) :=
  p.useAt (p:=Code.number) j (fun x => EC.number x hc)

@[macro_inline] def equal {a b : ℕ} {p q : Code W Index}
    (f : EC p c a) (g : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (eqCode p q) c 0 :=
  EC.cond (f.le g hc) (fun _ => g.le f (by omega))
    (fun _ => EC.flag false (by omega)) (by omega)

@[macro_inline] def vacant (l : Reader E ℕ) (p : Prices n I) (o : OwnerMap n I E)
    (j : Slot n I) (hc : charge n I E ≤ c := by decide) :
    EC (openCode (W:=W) l.view p.view o.view j) c (limit (Fintype.card (Slot n I))+0+1) := by
  unfold charge at hc
  refine o.useAt (p:=fun i => openCode (W:=W) l.view p.view (fun _ => i) j)
    (a:=0) (c:=c) j ?_
  rintro (_|y)
  · exact EC.flag true (by omega)
  exact EC.cond (equal (price l y (by omega)) (price p j (by omega)) (by omega))
    (fun _ => EC.cond (EC.atIdx EC.snd y (by omega))
      (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega))
    (fun _ => EC.flag false (by omega)) (by omega)

@[macro_inline] def edge (l : Reader E ℕ) (p : Prices n I) (o : OwnerMap n I E)
    (s : ℕ) (x : E) (j : Slot n I) (hc : charge n I E ≤ c := by decide) :
    EC (edgeCode l.view p.view o.view (Cache.entry s) x j) c 0 := by
  have h := hc
  unfold charge at h
  exact EC.cond
    (equal (price p j (by omega))
      (EC.plus (price l x (by omega)) (EC.number 1 (by omega)) (by omega)) (by omega))
    (fun _ => EC.cond (EC.cond
      ((EC.fst.seq (cacheEntry s j x (by omega))).isZero (by omega))
      (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega))
      (fun _ => vacant l p o j hc) (fun _ => EC.flag false (by omega)) (by omega))
    (fun _ => EC.flag false (by omega)) (by omega)

@[noinline, nospecialize] def edges (l : Reader E ℕ) (p : Prices n I)
    (D : Finset E) (o : OwnerMap n I E) (s : ℕ) (x : E)
    (hc : charge n I E+fee I+4 ≤ c := by decide) :
    EF (Paint.edges l.view p.view D o.view (Cache.entry s) x) c (fee I+fee E+15) := by
  have h := hc
  unfold charge at h
  have ht : fee (Slot n I) = 1+fee I+1 := rfl
  let q := EF.scanAll (p:=edgeCode l.view p.view o.view (Cache.entry s) x)
    (c:=c) (a:=0) (fun j => edge l p o s x j (by omega)) (by omega)
  exact (q.runOn (EC.arg.pair (EC.buildSet D (by omega)))).mono le_rfl (by omega)

end Rank2.Online.Batch.Dye
