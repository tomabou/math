import Rank2.OnlineDelay.Panels
import Rank2.OnlineDelay.Display
import Rank2.OnlineDelay.Append

/-!
A separate linear charge covers the eager enumeration of finite
dictionaries in the delayed blocks. The same charge works on the
path that rejects a candidate minor and in zero size.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {A B : Wire}
    {m n p b s a d x w N : ℕ}

def setupFee (n : ℕ) := 8192*(n+1)

/-- At most one copy of each of the five axes in the four input
panels, then headers for the two square solves, two multiplications
and the short row solve. A line is a pair of positions. The right
side bound is available at every call, even if the selected set is empty. -/
theorem axes (hp : p ≤ 4 * width m) :
    256*((n+p+2*m+2*s+2*a+1) + 2*(2*s+1) + (n+2*s+1) +
      (2*m+2*s+1) + (p+2*s+1)) ≤ setupFee (preload m n s a) := by
  unfold width at hp
  unfold setupFee preload
  omega

theorem fee_credit (hx : Credit N 65536 b w x) (h : n ≤ w) :
    Credit N 65537 (b+1) w (x+setupFee n) := by
  have hh : setupFee n ≤ (w+1)*rate (N+w) := by
    rw [setupFee,Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ((by decide : 8192 ≤ 16384).trans (rate_large _))
  unfold Credit
  apply (Nat.add_le_add hx hh).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Same value and height as the original closure. -/
@[macro_inline] def setup {q : Code A B} (e : EC q 65536 b) (n : ℕ) (hn : AtLeast q n) :
    EC q 65537 (b+1) where
  run g y := tick (e.run g y) (setupFee n)
  ok := by
    intro K _ _ N h y z hy
    have hu := e.ok h hy
    exact ⟨hu.rep,hu.peak,fee_credit hu.paid (hn h z)⟩
  same := fun h g y => (e.same h g y).tick _

variable [Address I] [Address V] [Listing I] [Listing V]

@[macro_inline] def columns (q : Kernel) (g : ℕ → ℕ)
    {o : View A I J (Line a)} (e : Source o) (l : V → J)
    (rows : ℕ) (he : Fintype.card I = rows)
    (hi : Listing.fee I ≤ 32) (hv : Listing.fee V ≤ 32) :
    EC (cols q g o l) 65537 22529 :=
  (setup (colsEC q g e l hi hv) (rows+2*a)
    (AtLeast.weaken (cols_floor q g o l) (by rw [he]))).up (by decide)

theorem display_floor (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :
    AtLeast (display σ (load q n p a d σ)) (preload m n s a) := by
  unfold display
  apply AtLeast.weaken (AtLeast.keep (AtLeast.seq (AtLeast.none _) (load_floor q n p a d σ))
    (AtLeast.none _))
  omega

theorem change_floor (z : Schemes) (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :
    AtLeast (change z q n p a d σ) (preload m n s a) := by
  unfold change moving
  apply AtLeast.weaken (AtLeast.keep (AtLeast.seq (AtLeast.none _) (load_floor q n p a d σ))
    (AtLeast.none _))
  omega

open UniformForest in
def paidScreens (q : Kernel) (m n p d a : ℕ) :
    Display (access q m n p d a) 65537 22529 where
  atMask r B hr :=
    Eq.mp (shiftAxes (x:=r.valid.embedding r.bucket) (y:=Component.points B.spec)
      hr.card hr.atIndex
      (fun _ σ => EC (display σ (load q n p a d σ)) 65537 22529))
      (setup (displayEC q n p a d (r.valid.embedding r.bucket)) (preload m n r.size a)
        (display_floor q n p a d (r.valid.embedding r.bucket)))

end Rank2.OnlineDelay

