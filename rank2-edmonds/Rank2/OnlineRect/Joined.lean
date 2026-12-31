import Rank2.OnlineMatrix.Strips
import Rank2.Forest.Scale
import Rank2.Large.Reduce

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Matrix Code Run Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] {p : Product I J (Fin n)}

noncomputable def joined (p : Product I J (Fin n)) (k : ℕ) : Product I J (Fin k × Fin n) :=
  (terms p k).seq (matrix fun i j => fixedSum fun a => get (atIdx .arg a) i j)

theorem joined_ok (hp : Valid p w H) (k : ℕ) :
    Valid (joined p k) (sharedW (Fintype.card I) (Fintype.card J) n k w) (H+k) := by
  intro K _ _ g d e b c B C hB hC
  have hr := Code.tab_meets (fun a => (step_meets hp hB hC a).1)
  rw [Fintype.card_fin] at hr
  have hd := mul_ne_zero hB.pos hC.pos
  have hb : ValidScale g (b+c+H) (d*e) :=
      (hB.bound.mul hC.bound).mono (Nat.le_add_right ..)
  let x : Table (Fin k) (Mat I J) K := fun a => piece B C a
  have hm (i : I) (j : J) :
      Computes g (fixedSum fun a => get (atIdx .arg a) i j) x ((B*C) i j)
        (7*k+1) (d*e) (b+c+H+k) := by
    rw [piece_sum]
    have hq (a : Fin k) :
        Reads g (atIdx .arg a) x (piece B C a) 2 (b+c+H+2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
    simpa only [Fintype.card_fin] using fixedSum_computes hd hb
      (fun a => get_computes i j (hq a) (step_meets hp hB hC a).2)
  obtain ⟨hw,hv⟩ := matrix_computes hd
    (hb.mono (Nat.le_add_right ..)) hm
  rw [← Nat.add_assoc]
  exact ⟨(seq_meets hr hw).weaken le_rfl (by omega),hv⟩

variable [Address I] [Address J] [Listing I] [Listing J]

@[macro_inline] def joinedEC (e : EC p c 0) (k : ℕ)
    (hc : 48+Listing.fee I+Listing.fee J ≤ c) :
    EC (joined p k) c (12+Listing.fee I) := by
  emit_ec [e]

end Rank2.OnlineRect

