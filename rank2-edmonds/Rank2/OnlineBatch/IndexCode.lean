import Rank2.OnlineBatch.Directory
import Rank2.Large.IndexCode

/-! Index both bucket arrays. The colour classes are requested through
a measured dictionary, one lookup per class. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {X U T I C J : Type} {A B : Wire} {l c a N w H D : ℕ}
    [Fintype U] [Address U] [Listing U] [DecidableEq U]
    [Fintype T] [Address T] [Listing T] [Fintype I] [Address I] [Listing I]
    [Fintype C] [Address C] [Listing C] {u : Scheme N w H D}

@[macro_inline] def Reader.useAt {p : J → Code A B} (d : Reader I J) (i : I)
    (e : ∀ j, EC (p j) c a) :
    EC (p (d.view i)) c (limit (Fintype.card I)+a+1) :=
  EC.fetch (fun _ => d.read i) rfl (d.work i) (d.peak i)
    (fun j h => by rw [Reader.view,← h]; exact e j)

@[macro_inline] def EC.unitEntry (i j : U) (hc : 0 < c := by decide) :
    EC (Flow.unitEntry (W:=A) i j) c 0 := by
  let e (u v : U) :
      EC (Code.le (A:=A) (.number (Address.key (some u))) (.number (Address.key (some v)))) c 0 :=
    EC.le (EC.number _ hc) (EC.number _ hc) hc
  exact EC.cond (e i j) (fun _ => EC.cond (e j i)
    (fun _ => EC.lit true hc) (fun _ => EC.lit false hc) hc) (fun _ => EC.lit false hc) hc

namespace Batch.SchemeEC

@[macro_inline] def hashing (f : SchemeEC u) (k : Keys X U l) (cell : T → X)
    (B : Finset T) (s : Bool)
    (hc : fee I+fee U+fee T+12 ≤ c := by decide) :
    EC (u.hashing (I:=I) k cell B s) c (fee U+fee I+10) := by
  let g : EC (Code.getRows id ((↑) : B → T) : Code (Mat I T) (Mat I B)) c (fee I+1) :=
    by emit_ec
  let v := f.pinv g (by change 8+fee I+1 ≤ c;omega)
  let w := f.times v EC.arg (by change 8+1+fee T+fee I ≤ c;omega)
  let a : EC (Scheme.bin (I:=I) k cell B s) c (fee U+1) :=
    EC.tab (a:=2) (fun i => EC.tab (a:=0)
      (fun j => EC.unitEntry i (k.key s (cell j.val)) (by omega))
      (by change 0+1+1 ≤ c;omega)) (by omega)
  exact (f.times a w (by change 8+fee U+fee T+1 ≤ c;omega)).mono le_rfl (by omega)

@[macro_inline] def indexCode (f : SchemeEC u) (k : Keys X U l) (cell : T → X)
    (B : Reader C (Finset T))
    (hc : limit (Fintype.card C)+fee I+fee U+fee T+fee C+16 ≤ c := by decide) :
    EC (u.indexCode (I:=I) k cell B.view) c (fee C+3) :=
  EC.tab (a:=limit (Fintype.card C)+(fee U+fee I+10)+1)
    (fun i => B.useAt (p:=fun D => u.hashing k cell D i.2) i.1
      (fun D => f.hashing k cell D i.2 (by omega)))
    (by change _+(fee C+1+1)+1 ≤ c;omega)

end Batch.SchemeEC
end Rank2.Online
