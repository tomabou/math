import Rank2.OnlineBatch.Copies
import Rank2.Large.Detect

/-! Rank reduction of rectangular panels and numerical detection of
a nonzero product. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {I T J : Type} [Fintype I] [Fintype T] [Fintype J]
    [Address I] [Address T] [Address J] [Listing I] [Listing T] [Listing J]
    {c a b : ℕ} {A : Wire}

@[macro_inline] def transpose
    (hc : fee I+fee T+6 ≤ c := by decide) :
    EC (Code.tr (I:=I) (J:=T)) c (fee T+1) := by emit_ec

@[macro_inline] def shrink [DecidableEq T]
    (hc : 3*fee T+2*fee I+16 ≤ c := by decide) :
    EF (Dense.shrink (I:=I) (T:=T)) c (fee I+fee T+10) :=
  ((denseAll ∅ I hc).runOn (transpose (by omega))).mono le_rfl (by omega)

@[macro_inline] def checkProduct {p : Code A (Mat I T)} {q : Code A (Mat T J)}
    (e : EC p c a) (f : EC q c b) (s : I × J)
    (hc : a+b+fee T+8 ≤ c := by decide) : EC (Detect.test p q s) c 0 := by
  emit_ec [e,f]

@[macro_inline] def detect {p : Code A (Mat I T)} {q : Code A (Mat T J)}
    (e : EC p c a) (f : EC q c b) (hc : a+b+fee T+8 ≤ c := by decide) :
    EF (Detect.scanAll p q) (c+fee (I × J)+1) (1+fee (I × J)+1) :=
  EF.scanAll (p:=Detect.test p q)
    (fun s => (checkProduct e f s hc).mono (by omega) le_rfl) (by omega)

end Rank2.Online.Batch
