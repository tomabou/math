import Rank2.UniformForest.Parcel
import Rank2.UniformForest.ByBit
import Rank2.UniformForest.Scope
import Rank2.UniformForest.Kernel
import Rank2.OnlineLocal.Forest
import Rank2.Forest.ExpandCode

/-! Execute an entire expansion with counted access to the old forest.
Only a vector of optional pointers, two flags, and a bit vector are
retained in addition to the compact list of tested row hits. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest Fast Expansion
namespace Activation
variable {A B : Wire} {c d : ℕ}
    {e : Fin n → Fin p} {z : Code A (Point d)}
    {r : Code A (Mat (Line m) (Fin n))} {V : Code A (Mat (Fin p) Unit)}
    {f : Bank A (Line m) (Line m)} {uV : Bank A (Line m) Unit}
    {W : Code A (Point n)} {Y : Code A Scalar}
    {s : Separate d (m*2) n} {q : Avoid d (m*4) 2}

variable {M : Memory m p} {D : Sheet m} {E : Support m} {pins : Pointers E p}
    {a : Spots m p}

structure Stamp (M : Memory m p) (pins : Pointers E p) (e : Fin n → Fin p) where
  hit : Window m n
  fresh : Parcel m p
  ok : Valid M (Panel.picture pins e hit) fresh

noncomputable def Stamp.view (y : Stamp M pins e) := Panel.picture pins e y.hit

namespace Feeds

@[macro_inline] def preserve (F : Feeds z e r V uV f s q c b) :
    EC (Code.pair V (Code.matrix uV)) c (3*b+580) := by
  have := F.floor
  emit_ec [F.probe,F.live]

open scoped Classical in
@[macro_inline] def column (F : Feeds z e r V uV f s q c b)
    (hd : Describes D M) (y : Stamp M pins e) :
    FF' (V:=fun _ : Expansion m p => Columns m p)
      (if M.forest.active = y.view.region then
         Flow.send y.view (.pair V (Code.matrix uV))
       else Flow.send y.view (refresh M z e r V uV f s q))
      (Stamp.view (M:=M) (pins:=pins) (e:=e)) c (3*b+580+1) :=
  FF'.byBit y.fresh.same (show y.fresh.same=true ↔ M.forest.active = y.view.region
    from y.ok.same) (fun _ => FF'.send y F.preserve)
      (fun _ => FF'.send y (F.fresh hd))

@[macro_inline] def expand (F : Feeds z e r V uV f s q c b)
    (hd : Describes D M) (ha : a.Model pins) :
    FF' (Expansion.run M pins z e r V uV f s q)
      (Stamp.view (M:=M) (pins:=pins) (e:=e)) c (98*m+3*b+660) := by
  have hc := F.floor
  let panel := Panel.get F.panel (by omega) (by omega)
  -- The old pointer and map tables are read by `build`.
  unfold Expansion.run
  apply FF'.pad
  apply (scan panel pins e).bind (b':=3*b+580+1+(96*m+72)+1)
  · intro x
    let t := build D a F.map x
    have ht : Post t (96*m+72) 0 (Valid M (Panel.picture pins e x)) := by
      exact (show Valid M (Panel.picture pins F.map x) = Valid M (Panel.picture pins e x)
        from by rw [funext F.spec]) ▸ valid ha hd F.map x
    exact FF'.charge t ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩
      (F.column hd ⟨x,t.val,ht.val⟩)
  · omega
end Feeds
end Activation
end Rank2.UniformForest
