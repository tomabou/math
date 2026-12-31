import Rank2.OnlineLocal.ReachPack
import Rank2.Auto.Addition
import Rank2.Online.Composite

/-! In the local reachability routine the dimensions are small
enough that the three explicit loops may use the cubic budget.
All summation indices now have concrete enumerators. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach
variable {m d c a b t : ℕ} {W : Wire} {I J S : Type}
    [Fintype I] [Fintype J] [Fintype S]
    [Address I] [Address J] [Address S]
    [Listing I] [Listing J] [Listing S]

def mult (I J S : Type) [Fintype I] [Fintype J] [Fintype S]
    [Address I] [Address J] [Address S] [Listing I] [Listing J] [Listing S]
    (hc : Listing.fee I + Listing.fee J + Listing.fee S + 16 ≤ c) :
    EC (Reach.dot (I:=I) (J:=J) (S:=S)) c (Listing.fee I+1) := by emit_ec

@[macro_inline] def times {p : Code W (Mat I S)} {q : Code W (Mat S J)}
    (x : EC p c a) (y : EC q c b)
    (hc : Listing.fee I+Listing.fee J+Listing.fee S+16 ≤ c) :
    EC (Reach.times p q) c (a+b+1+(Listing.fee I+1)+1) :=
  (x.pair y).seq (mult I J S hc)

def evalMatrix (d m : ℕ) : EC (Reach.value d m) 128 128 := by
  emit_ec [packed,diagonal,@times]

@[macro_inline] def feedback (d : ℕ) {p : PivotCode m} (e : EC p c a)
    (hc : 128 ≤ c) : EC (center d p) c (a+224) := by
  let f : EC (blocks d m) c 16 := (packed d m).mono hc le_rfl
  let g : EC (Reach.value d m) c 128 := (evalMatrix d m).mono hc le_rfl
  show EC (center d p) c (a+224)
  emit_ec [f,g,e,@times]

@[macro_inline] def base (d : ℕ) {p : PivotCode m} (e : EC p c a)
    (hc : a+256 ≤ c) : EC (repeatBase d p) c 2 := by
  let f : EC (center d p) c (a+224) := feedback d e (by omega)
  let u := (zero m (AskTrial d m)).mono (d:=c) (by omega) le_rfl
  unfold repeatBase
  refine EC.tab (a:=a+248) (fun i => ?_) (by rw [Auto.feeFin];omega)
  split
  · exact (EC.pair u (EC.seq (.seq .fst .snd) (.seq .snd .fst))).control.pad (by omega)
  · exact (EC.pair (EC.seq .snd .snd) (EC.seq .snd f)).control.pad (by omega)

@[macro_inline] def answer {p : Core d m} {q : PivotCode m} {r : Align m d}
    (u : EC p c a) (e : EC q c b) (y : EC r c t) (hc : b+256 ≤ c) :
    EC (resolve p q r) c (a+t+36) := by
  let x : EC (query p) c (a+28) := queryAt u (by omega)
  let z : EC (repeatBase d q) c 2 := base d e hc
  show EC (resolve p q r) c (a+t+36)
  emit_ec [x,z,y]

end Rank2.OnlineLocal.Border
