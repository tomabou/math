import Rank2.Forest.Pack
import Rank2.Online.Meter
import Rank2.Online.Prepare
import Rank2.Auto.Emit

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online
open Forest Forest.Circuit Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α : Type} {u s v t p : ℕ} {l : List (Test α)}

variable {r : Code A B} {x y v : ℕ}

theorem paid (h : Credit N c a w x) (hz : y+16 ≤ 16384*(n+1)) (hw : n ≤ w) :
    Credit N (c+1) (a+1) w (y+16+x) := by
  unfold Credit at *
  have hp := hz.trans (Nat.mul_le_mul (rate_large (N+w)) (Nat.add_le_add_right hw 1))
  apply le_trans (Nat.add_le_add hp h)
  rw [Nat.mul_comm _ (w+1),← Nat.add_mul]
  exact le_of_eq (by ring)

@[macro_inline] def prepay {q : I} (t : Unit → Run I)
    (ht : (t ()).val = q) (hw : (t ()).work+16 ≤ 16384*(n+1)) (hz : (t ()).peak = 0)
    (e : ∀ i, i = q → EC r c a) (h : AtLeast r n) : EC r (c+1) (a+1) where
  run g x :=
    let p := t ()
    let z := (e p.val ht).run g x
    ⟨z.val,p.work+16+z.work,max p.peak z.peak⟩
  ok := by
    intro K _ _ N g x y hx
    have hs := (e _ ht).ok g hx
    exact ⟨hs.rep,by simp only [hz,Nat.zero_max];exact hs.peak,paid hs.paid hw (h g y)⟩
  same := by
    intro K _ _ g g' x
    have hs := (e _ ht).same g g' x
    exact ⟨hs.1,congrArg ((t ()).work+16+·) hs.2⟩

theorem tally (q : Access A α s) (l : List (Test α)) (u : ℕ) : AtLeast (q.pack l u) u := by
  unfold Access.pack
  refine AtLeast.weaken (AtLeast.pair (AtLeast.none _) (AtLeast.pair (AtLeast.tab _) (AtLeast.none _))) ?_
  simp only [Merge.Slot,Fintype.card_prod,Fintype.card_fin]
  omega

end Rank2.OnlinePack

