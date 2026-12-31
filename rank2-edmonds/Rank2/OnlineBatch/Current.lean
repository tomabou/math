import Rank2.OnlineBatch.Scale
import Rank2.Large.Current

/-! The original matrices and the accumulated point are immutable inputs.
Only the two compact pivot masks are enumerated. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.SchemeEC
open Large Listing
variable {n m w H D c : ℕ} {I J : Type}
    [Fintype I] [Address I] [Fintype J] [Address J] {u : Scheme n w H D}

@[macro_inline] def diagonal (W : Finset (Line m)) (hc : 8 ≤ c := by decide) :
    EC (Site.diagonal W) c 2 := by
  refine EC.tab (a:=2) (fun i => EC.tab (a:=1) (fun j => ?_)
    (by change 1+1+1 ≤ c;omega)) (by change 2+1+1 ≤ c;omega)
  exact EC.branchI (fun _ => EC.atIdx EC.arg i.val.1 (by omega))
    (fun _ => EC.lit false (by omega))

@[macro_inline] def current (f : SchemeEC u) (α : Site m I J) (hc : 16 ≤ c := by decide) :
    EC (Site.current u α) c 110 := by
  let l : EC (Code.seq .fst .fst : Code (Site.Context m I J) _) c 3 := by emit_ec
  let p : EC (Code.seq .fst (.seq .snd .fst) : Code (Site.Context m I J) _) c 5 := by emit_ec
  let r : EC (Code.seq .fst (.seq .snd .snd) : Code (Site.Context m I J) _) c 5 := by emit_ec
  let t : EC (Code.seq .snd (Site.diagonal α.W) : Code (Site.Context m I J) _) c 4 := EC.snd.seq (diagonal (c:=c) α.W (by omega))
  let y := f.resolvent (cut α.W α.W p (by omega)) t (by change 3*1+8 ≤ c;omega)
  let a := f.times (cut α.Y α.W l (by omega)) y (by change 8+1+1+1 ≤ c;omega)
  let b := f.times a (cut α.W α.Z r (by omega)) (by change 8+1+1+1 ≤ c;omega)
  let z := f.pinv b (by change 8+1+1 ≤ c;omega)
  exact (l.pair (p.pair (r.pair (y.pair z)))).mono le_rfl (by simp only [Auto.feeSet];omega)

end Rank2.Online.Batch.SchemeEC
