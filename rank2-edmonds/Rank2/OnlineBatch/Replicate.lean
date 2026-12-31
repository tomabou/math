import Rank2.OnlineBatch.Copies
import Rank2.OnlineBatch.Pin
import Rank2.Large.BeginHistory

/-! Initialize the level stack. The common layer is computed once.
Copying every further descriptor has a tick in the source program. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {s m c : ℕ} {B T : Type} [Fintype B] [Address B] [Listing B]
    [Fintype T] [Address T] [Listing T]

omit [Fintype B] [Address B] [Listing B] [Fintype T] [Address T] [Listing T] in
theorem copies_time (B T : Type) (m s q : ℕ) :
    AtLeast (Layers.copies B T m s q) (q+1) := by
  induction q with
  | zero => intro K _ _ h x;exact le_rfl
  | succ q ih =>
    rw [Layers.copies]
    exact AtLeast.weaken (AtLeast.pair (m:=1) (fun _ _ => le_rfl) ih) (by omega)

variable {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]

@[noinline, nospecialize] def blank (m s q : ℕ) (I J B : Type)
    [Fintype I] [Address I] [Listing I] [Fintype J] [Address J] [Listing J]
    [Fintype B] [Address B] [Listing B] (hc : fee I+fee J+fee B+34 ≤ c := by decide) :
    EC (Trial.History.blank m s q I J B) c (2*fee B+39) := by
  let e := bankStart (c:=c) (E:=J) (I:=Line m) s B (by change fee J+3+fee B+16 ≤ c;omega)
  let f := stackStart (c:=c) B (AddrSet (Line m) I) m s q
    (by change 3+(fee I+3+1)+1+fee B+24 ≤ c;omega)
  exact ((EC.fst.seq e).pair (EC.snd.seq f)).mono le_rfl (by omega)

end Rank2.Online.Batch
