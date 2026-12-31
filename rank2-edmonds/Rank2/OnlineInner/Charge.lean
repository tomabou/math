import Rank2.Online.Range

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online
variable {m d k L c a b : ℕ} {A B : Wire}


/-! In a post-order traversal the nonrecursive suffix pays for the
loop step. The entrance fee of the traversal is charged only once. -/
variable {D : Wire} {u v w z N C : ℕ}

theorem trailing (h : Credit N c a w u) (g : Credit (N+w) C b z v)
    (hz : 1 ≤ z) (hc : C+b+1 ≤ c) :
    Credit N c a (w+z) (u+v+16) := by
  have hx : u ≤ (c*w+a)*rate (N+(w+z)) :=
    h.trans (Nat.mul_le_mul_left _ (rate_mono (by omega)))
  have hy : v ≤ (C*z+b)*rate (N+(w+z)) := by
    rw [← Nat.add_assoc];exact g
  have ht : 16 ≤ 1*rate (N+(w+z)) := by
    rw [Nat.one_mul];exact le_trans (by decide) (rate_large _)
  apply (Nat.add_le_add (Nat.add_le_add hx hy) ht).trans
  rw [← Nat.add_mul,← Nat.add_mul,Nat.mul_add c]
  apply Nat.mul_le_mul_right
  have hs := Nat.le_mul_of_pos_right (b+1) hz
  have hl := Nat.mul_le_mul_right z hc
  rw [Nat.add_mul,Nat.add_mul] at hl
  rw [Nat.add_mul] at hs
  omega

@[macro_inline] def keepStep {p : Code A B} {q : Code (Both A B) D}
    (e : EC p c a) (f : EC q C b) (h : AtLeast q 1)
    (hc : C+b+1 ≤ c := by decide) : EC (.keep p q) c a where
  run h x := Online.chain (e.run h x) (fun v => f.run h (x,v))
  ok := by
    intro K _ _ N g x y hx
    have hp := e.ok g hx
    have hq := f.ok g ((hx.mono (Nat.le_add_right ..)).pair hp.rep)
    exact ⟨hq.rep.mono (by simp only [Nat.add_assoc]; exact le_rfl),
      congrArg₂ max hp.peak hq.peak,trailing hp.paid hq.paid (h g _) hc⟩
  same := fun h g x => Same.chain (e.same h g x) (fun y => f.same h g (x,y))

theorem test_floor {p : Code A Flag} {q r : Code A B} :
    AtLeast (.cond p q r) 1 :=
  AtLeast.cond (AtLeast.none _) (AtLeast.none _) (AtLeast.none _)

theorem suffix_floor {p : Code A B} {q : Code (Both A B) D}
    (h : AtLeast q 1) : AtLeast (.keep p q) 1 :=
  AtLeast.keep (AtLeast.none _) h

end Rank2.OnlineInner
