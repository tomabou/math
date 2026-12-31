import Rank2.OnlineBatch.Issue
import Rank2.Large.Reporter

/-! The last nonzero numerical test must also preserve the attaining
row. The inverse and all diagonal scales are generated here. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.SchemeEC
open Large Listing
variable {d m n w H D a b v c : ℕ} {A : Wire} {T : Type} {u : Scheme n w H D}

@[macro_inline] def scales {p : Code A (Point m)}
    (e : EC p c a) (hc : a+10 ≤ c := by decide) :
    EC (Scheme.scalesOf p) c 4 := by
  have h : fee (Line m) = 3 := rfl
  refine EC.tab (a:=4) (fun i => EC.tab (a:=1) (fun j => ?_) (by omega)) (by omega)
  exact EC.branchI (fun _ => EC.atIdx e i.1 (by omega)) (fun _ => EC.lit false (by omega))

@[macro_inline] def resolvent [Fintype T] [Address T] [Listing T] [DecidableEq T]
    {p x : Code A (Mat T T)} (f : SchemeEC u)
    (e : EC p c a) (t : EC x c b) (hc : 3*fee T+8 ≤ c := by decide) :
    EC (u.resolvent p x) c (a+2*b+2*fee T+11) := by
  let r := minus (ident (A:=A) T (c:=c) (by omega)) (f.times e t (by omega)) (by omega)
  exact (f.times t (f.pinv r (by omega)) (by omega)).mono le_rfl (by omega)

@[macro_inline] def applyAt {p : Code A (Mat Unit (Line m))}
    {q : Code A (Mat (Line m) (Line m))} {x : Code A (Point m)}
    (f : SchemeEC u) (e : EC p c a) (t : EC q c b) (s : EC x c v)
    (hc : v+18 ≤ c := by decide) : EC (u.applyAt p q x) c (a+b+27) := by
  let r := f.resolvent t (scales s (by omega)) (by change 3*3+8 ≤ c;omega)
  exact (f.times e r (by change 8+1+3+3 ≤ c;omega)).mono le_rfl
    (by change a+(b+2*4+2*3+11)+2 ≤ _;omega)

@[macro_inline] def apply (f : SchemeEC u) (j : Line m) (hc : 18 ≤ c := by decide) :
    EC (Reporter.apply (T:=T) (d:=d) u j) c 37 :=
  f.applyAt (EC.fst.seq EC.fst) (EC.fst.seq (EC.snd.seq (EC.snd.seq EC.fst)))
    ((EC.snd.seq EC.snd).atIdx j (by omega)) hc

end Rank2.Online.Batch.SchemeEC
