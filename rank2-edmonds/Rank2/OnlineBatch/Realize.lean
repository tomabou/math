import Rank2.OnlineBatch.BorderLoop
import Rank2.OnlineBatch.Uniform

/-! Guarded online execution of all external calls. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Online.Batch
open Large Large.Batch Listing Polynomial
open OnlineLocal.Border
variable {Q l k c a : ℕ}

set_option maxHeartbeats 800000 in
@[noinline, nospecialize] def checkedRun {K : Type} [Field K] [DecidableEq K]
    (f : Guard ToolsPlan) (t : OnlineLocal.Border.Executes f.spec c a)
    (d n : ℕ) (J : Type) [Address J] (D : Measured J)
    (h : K → ℕ) (x : Storage
    (Both (Point d) (Both (Mat (Line n) (Line n)) (Mat (Line n) D.items))) K) :=
  (Border.complete (e:=f.spec d n) (t.resolve d n) (t.solve d n) D.items D.size
      (D.exact.trans (Fintype.card_coe _).symm) le_rfl t.ample).run h x

@[noinline, nospecialize] def checked (f : Guard ToolsPlan)
    (t : OnlineLocal.Border.Executes f.spec c a) (d n : ℕ)
    (J : Type) [Address J] (D : Measured J) :
    EC (tested (f.spec d n) D.items) (c+512) 32 where
  run h x := checkedRun f t d n J D h x
  ok := (Border.complete (e:=f.spec d n) (t.resolve d n) (t.solve d n) D.items D.size
      (D.exact.trans (Fintype.card_coe _).symm) le_rfl t.ample).ok
  same := (Border.complete (e:=f.spec d n) (t.resolve d n) (t.solve d n) D.items D.size
      (D.exact.trans (Fintype.card_coe _).symm) le_rfl t.ample).same

@[noinline, nospecialize] def realize (s : Guard (Schedule Q l))
    (f : Guard ToolsPlan) (g : Guard OnlineMerge.Align)
    (h : Realized s.spec f.spec g.spec)
    (t : OnlineLocal.Border.Executes f.spec c a) (z : OnlineMerge.ManyEC g.spec) :
    Uniform s.spec (c+512) where
  supply d m r hd he :=
    { gear :=
        { check := ⟨fun n J _ D =>
            by rw [h.test]; exact checked f t d n J D⟩
          align := ⟨fun n => by rw [h.merge]; exact z d n 3⟩ }
      shared := fun n u => by rw [h.align]; exact z d n u
      enough := by omega }

@[macro_inline] def runWith {s : Schedule Q l} {f : ToolsPlan} {g : OnlineMerge.Align}
    (h : Realized s f g)
    (t : OnlineLocal.Border.Executes f c a) (z : OnlineMerge.ManyEC g) :
    Uniform s (c+512) :=
  Guard.call (P:=fun v : Schedule Q l =>
    Realized v f g → Uniform v (c+512))
    (fun s => Guard.call (P:=fun v : ToolsPlan =>
      OnlineLocal.Border.Executes v c a → Realized s.spec v g → Uniform s.spec (c+512))
      (fun f t => Guard.call (P:=fun v : OnlineMerge.Align =>
        OnlineMerge.ManyEC v → Realized s.spec f.spec v → Uniform s.spec (c+512))
        (fun g z h => realize s f g h t z) g z) f t) s h

end Rank2.Online.Batch
