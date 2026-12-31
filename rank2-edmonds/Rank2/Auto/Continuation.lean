import Rank2.Online.Prepare

/-! In a divide and conquer call, the nonrecursive work pays for the
loop overhead. This keeps a common multiplier at every depth. -/
set_option autoImplicit false
namespace Rank2.Online
variable {N c d a b w v x y z : ℕ} {A B C : Wire}

theorem Credit.next (h : Credit N c a w x) (g : Credit (N+w) d b v y)
    (hv : 1 ≤ v) (hd : d ≤ c) (hc : d+a+b+1 ≤ c+z) :
    Credit N c z (w+v) (x+y+16) := by
  have he := Nat.mul_le_mul_right (v-1) hd
  rw [Nat.mul_sub_one,Nat.mul_sub_one] at he
  have h₁ := Nat.le_mul_of_pos_right d hv
  have h₂ := Nat.le_mul_of_pos_right c hv
  have ht : c*w+a+(d*v+b+1) ≤ c*(w+v)+z := by rw [Nat.mul_add];omega
  have hr := Nat.mul_le_mul_right (rate (N+(w+v))) ht
  unfold Credit
  apply le_trans _ hr
  rw [Nat.add_mul (c*w+a),← Nat.add_assoc N w v, Nat.add_assoc x y]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ (rate_mono (by omega))))
    (g.charge (z:=16) (by decide))

namespace EC
@[macro_inline] def thenWork {p : Code A B} {q : Code B C} (e : EC p c a)
    (f : EC q d b) (hq : AtLeast q 1) (hd : d ≤ c) (hc : d+a+b+1 ≤ c+z) :
    EC (.seq p q) c z where
  run h x := chain (e.run h x) (f.run h)
  ok := by
    intro K _ _ N h x y hx
    have h₁ := e.ok h hx
    have h₂ := f.ok h h₁.rep
    exact ⟨h₂.rep.mono (Nat.add_assoc ..).le,congrArg₂ max h₁.peak h₂.peak,
      h₁.paid.next h₂.paid (hq h _) hd hc⟩
  same := fun h g x => Same.chain (e.same h g x) (f.same h g)

@[macro_inline] def keepWork {p : Code A B} {q : Code (Both A B) C} (e : EC p c a)
    (f : EC q d b) (hq : AtLeast q 1) (hd : d ≤ c) (hc : d+a+b+1 ≤ c+z) :
    EC (.keep p q) c z where
  run h x := chain (e.run h x) (fun v => f.run h (x,v))
  ok := by
    intro K _ _ N h x y hx
    have h₁ := e.ok h hx
    have h₂ := f.ok h ((hx.mono (Nat.le_add_right ..)).pair h₁.rep)
    exact ⟨h₂.rep.mono (Nat.add_assoc ..).le,congrArg₂ max h₁.peak h₂.peak,
      h₁.paid.next h₂.paid (hq h _) hd hc⟩
  same := fun h g x => Same.chain (e.same h g x) (fun y => f.same h g (x,y))

end EC
end Rank2.Online
