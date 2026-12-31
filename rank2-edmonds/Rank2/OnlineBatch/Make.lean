import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Blocks
import Rank2.OnlineBatch.Requests
import Rank2.OnlineBatch.Upload
import Rank2.Large.AllBatches

/-! All three block computations for one site. The third loads only the
lists of rows of the relevant groups. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch.SchemeEC
open Large Listing
variable {n w H G c m d : ℕ} {u : Scheme n w H G} {I J O : Type}
    [Fintype I] [Address I] [Fintype J] [Address J]

@[macro_inline] def makeRaw (f : SchemeEC u) (α : Site m I J) (p : Districts (Fin m))
    (B E : Finset (Line m)) (U : Finset J)
    (hc : limit m+26 ≤ c := by decide) :
    EC (Site.make u α p.logical B E U) c 320 := by
  let l : EC (Code.seq (.fst (B:=Mat (Line m) (Line m))) α.left) (c-1) 3 := by emit_ec
  let r : EC (Code.seq (.fst (B:=Mat (Line m) (Line m))) α.rows) (c-1) 7 := by emit_ec
  let y : EC (Code.seq (.fst (B:=Mat (Line m) (Line m))) α.base) (c-1) 5 := by emit_ec
  let x : EC (Code.seq (.fst (B:=Mat (Line m) (Line m))) α.moved) (c-1) 9 := by emit_ec
  let q : EC (Code.seq (.fst (B:=Mat (Line m) (Line m))) α.pivot) (c-1) 9 := by emit_ec
  let t := (Panel.groupCols (c:=c-1) p ((↑) : E → Line m) (by omega)).via
    (EC.snd (A:=α.Frame))
  let v := f.inner B l y r x q (by omega)
  let z := f.rightBlock B α.W α.Z U r (by omega)
  let e := t.applyTo y B (by change 2+limit m+5+1+8 ≤ c-1;omega)
  let g := t.applyTo y α.W (by change 2+limit m+5+1+8 ≤ c-1;omega)
  let h := t.applyTo l α.Y (by change 2+limit m+3+1+8 ≤ c-1;omega)
  have le : c-1 ≤ c-1+1 := Nat.le_succ _
  let a := f.action (l.mono le le_rfl) (y.mono le le_rfl) (r.mono le le_rfl)
    (x.mono le le_rfl) (q.mono le le_rfl) e g h (by change 12+1 ≤ c-1+1;omega)
  exact ((v.mono le le_rfl).pair ((z.mono le le_rfl).pair a)).mono (by omega) (by decide)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def makeJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J) (p : Districts (Fin m))
    (B E : Finset (Line m)) (U : Finset J)
    (hc : limit m+26 ≤ c) :
    EC (Site.make guarded.spec.scheme α p.logical B E U) c 320 :=
  makeRaw f α p B E U hc

@[macro_inline] def make (f : SchemeEC u) (α : Site m I J) (p : Districts (Fin m))
    (B E : Finset (Line m)) (U : Finset J)
    (hc : limit m+26 ≤ c := by decide) :
    EC (Site.make u α p.logical B E U) c 320 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Site.make g.scheme α p.logical B E U) c 320)
    (fun g f => makeJob g f α p B E U hc)
    (Kernel.mk u) f

@[macro_inline] def build (f : SchemeEC u) (α : Site m I J) (p : Districts (Fin m))
    (B E : Finset (Line m)) (U : Finset J)
    (hc : limit m+26 ≤ c := by decide) :
    EC (Site.build (d:=d) (O:=O) u α p.logical B E U) c 330 :=
  EC.fst.pair ((EC.snd.seq EC.fst).pair
    ((EC.snd.seq EC.snd).seq (f.make α p B E U hc)))

end Rank2.Online.Batch.SchemeEC
