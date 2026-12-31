import Rank2.UniformForest.Signals
import Rank2.OnlineLocal.Range

/-! Generate the writes of the row injection in its canonical ordinal
order. At runtime the injection is supplied by the exposed column list. -/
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

@[macro_inline] def replace {u : Code A (Table (Fin p) B)} {v : Fin n → Code A B}
    (e : Fin n → Fin p) (x : EC u c b) (y : ∀ i, EC (v i) c b)
    (hc : 2*b+1 ≤ c) : EC (ReplaceRows.replace e u v) c b :=
  OnlineLocal.rangeLoop n (P:=fun l => EC (ReplaceRows.writeRows e u v l) c b)
    (fun _ => x) fun i _ next =>
      ((next ()).write (EC.addr (e i) (by omega)) (y i) (by omega)).up (by omega)

@[macro_inline] def image (x : EC r c b) (w : EC W c b) (hc : b+8 ≤ c)
    (i : Line m) (j : Unit) : EC (images r W i j) c 0 := by
  emit_ec [x,w]

@[macro_inline] def augmentation (e : Fin n → Fin p) (v : EC V c b) (w : EC W c b)
    (y : EC Y c b) (hc : 2*b+16 ≤ c) :
    EC (augmented e V W Y) c (b+2) := by
  apply replace e (v.up (by omega))
  · intro i
    emit_ec [v,y,w]
  · omega

@[macro_inline] def ready (e : Fin n → Fin p) (x : EC r c b) (v : EC V c b)
    (h : ∀ i j, EC (uV i j) c b) (w : EC W c b) (y : EC Y c b)
    (hc : 2*b+16 ≤ c) : EC (columns e r V uV W Y) c (b+10) := by
  have ht : EC (Code.matrix (Bank.add uV (Bank.scale Y (images r W)))) c 6 := by
    emit_ec [h,w,x,y]
  exact ((augmentation e v w y hc).pair ht).up (by omega)

@[macro_inline] def split (ez : EC z c b) (er : EC r c b)
    (es : EC s c 32) (hc : b+8 ≤ c) :
    EC (separate z r s) c (b+36) := by
  emit_ec [ez,er,es]

end Activation
end Rank2.UniformForest
