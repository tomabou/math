import Rank2.OnlineBatch.Look

/-! Decode one colour class. Both bucket scans are explicit loops
over ordered keys. Only the successful branch runs the alignment test. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Signs
open Large Listing
variable {X U T C : Type} {l c : ℕ}
    [Fintype X] [Address X] [Numbered X] [Fintype U] [Address U] [Listing U] [Numbered U]
    [Fintype T] [Address T] [Fintype C] [Address C] [Listing C]

@[noinline, nospecialize] def verify (M : Signs X T C) (k : Keys X U l) (x : X) (j : C)
    (r : Option X) (hc : 3*limit (Fintype.card X)+fee C+fee U+20 ≤ c := by decide) :
    EF (Look.verify k M.logical x j r) c 1 := by
  rcases r with _|y
  · rw [Look.verify]; exact EF.ret _
  rw [Look.verify]
  let g : EC (Code.seq .fst (.seq .fst (Look.aligned k M.logical x y)) : Code (Look.Board C U T X) _) c 4 := EC.fst.seq (EC.fst.seq (M.aligned (c:=c) k x y hc))
  refine EF'.mono (a:=0) ?_ le_rfl (by omega)
  exact EF'.test (M.inspect y j (by omega)) (fun _ =>
    EF'.test g (fun _ => EF.ret _) (fun _ => EF.ret _) (by omega))
    (fun _ => EF.ret _) (by omega)

@[noinline, nospecialize] def probe (M : Signs X T C) (x : X) (j : C)
    (hc : limit (Fintype.card X)+fee U+12 ≤ c := by decide) :
    EF (Look.probe (U:=U) M.logical x j) c (2*fee U+51) := by
  let p (b : Bool) := (EF.scanAll (p:=Look.locate (U:=U) M.logical x j b) (c:=c)
    (a:=limit (Fintype.card X)+1) (fun i => M.locate x j b i (by omega)) (by omega)).left
      (Keys.Directory U)
  unfold Look.probe
  exact (EF'.bind (view:=id) (p false) (fun i =>
    EF'.bind (view:=id) (p true) (fun t => (lookup (X:=X) (c:=c) i t (by omega)).right _))).mono
      le_rfl (by omega)

@[noinline, nospecialize] def ask (M : Signs X T C) (k : Keys X U l)
    (x : X) (j : C)
    (hc : 3*limit (Fintype.card X)+fee C+fee U+20 ≤ c := by decide) :
    EF (Look.ask k M.logical x j) c (2*fee U+64) := by
  unfold Look.ask
  exact (EF'.bind (view:=id) ((M.probe x j (by omega)).left _)
    (fun r => M.verify k x j r hc)).mono le_rfl (by omega)

end Rank2.Online.Batch.Signs
