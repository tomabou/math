import Rank2.OnlineDelay.Panel
import Rank2.OnlineRect.Part
import Rank2.Auto.Emit

/-! Common accessors for any of the three unmaterialized blocks.
An index function is called only for the cell being copied. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay
variable {m n p a : ℕ} {A : Wire}
  {I J U V : Type} [Fintype I] [Fintype J] [Address I] [Address J]
  [Fintype U] [Fintype V] [Address U] [Address V]

structure Source (o : View A I J (Line a)) where
  old : EC o.old 65536 8
  col : EC o.col 65536 8
  row : EC o.row 65536 8

def west (m n p a : ℕ) : Source (View.left m n p a) :=
  ⟨by emit_ec,by emit_ec,by emit_ec⟩
def center (m n p a : ℕ) : Source (View.core m n p a) :=
  ⟨by emit_ec,by emit_ec,by emit_ec⟩
def east (m n p a : ℕ) : Source (View.right m n p a) :=
  ⟨by emit_ec,by emit_ec,by emit_ec⟩

@[macro_inline] def viewEC [Listing U] [Listing V] {o : View A I J (Line a)}
    {q : MM.Product U V (Line a)} (e : Source o) (v : EC q 65536 1024)
    (r : U → I) (l : V → J) (hu : Listing.fee U ≤ 32) (hv : Listing.fee V ≤ 32) :
    EC (o.showAt q r l) 65536 1280 := by
  emit_ec [v,e.old,e.col,e.row]

@[macro_inline] def colsEC [Listing I] [Listing V] (q : Kernel) (g : ℕ → ℕ)
    {o : View A I J (Line a)} (e : Source o) (l : V → J)
    (hi : Listing.fee I ≤ 32) (hv : Listing.fee V ≤ 32) :
    EC (cols q g o l) 65536 1280 :=
  viewEC e (q.colsEC g I V (Line a) (by decide)
    (by rw [show Listing.fee (Line a)=3 from rfl];omega)) id l hi hv

@[macro_inline] def rowsEC [Listing U] [Listing J] (q : Kernel) (g : ℕ → ℕ)
    {o : View A I J (Line a)} (e : Source o) (r : U → I)
    (hu : Listing.fee U ≤ 32) (hj : Listing.fee J ≤ 32) :
    EC (rows q g o r) 65536 1280 :=
  viewEC e (q.rowsEC g U J (Line a) (by decide)
    (by rw [show Listing.fee (Line a)=3 from rfl];omega)) r id hu hj

@[macro_inline] def matrixEC [Listing I] [Listing J] (q : Kernel) (b s : ℕ)
    {o : View A I J (Line a)} (e : Source o)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32) :
    EC (matrix q b s o) 65536 1280 :=
  viewEC e (q.sumEC I J (Line a) (steps b s) (by decide)
    (by rw [show Listing.fee (Line a)=3 from rfl];omega)) id id hi hj

@[noinline,nospecialize] def partEC [Listing I] [Listing J]
    (R : UniformMM.Config) (m n p b a s : ℕ) (r : I → Line m) (l : J → Line m)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32) :
    EC (OnlineRect.part R m n p b a s r l) 65536 1280 :=
  viewEC (center m n p a)
    ((small R (width s)).sumEC I J (Line a) (steps (width s) (2*b+width s)) (by decide)
      (by rw [show Listing.fee (Line a)=3 from rfl];omega)) r l hi hj

end Rank2.OnlineDelay
