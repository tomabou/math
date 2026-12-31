import Rank2.Auto.Continuation
import Rank2.OnlineLocal.Range

/-! A loop over a numeric range. Each nonempty iteration can use some
of its budget to prepare the next index. No list of indices is stored. -/
set_option autoImplicit false
namespace Rank2.Online
variable {N n c d a b w v x y z : ℕ} {A B C : Wire}

theorem Credit.front (h : Credit N d a w x) (g : Credit (N+w) c b v y)
    (hw : 1 ≤ w) (hd : d ≤ c) (hc : d+a+b+1 ≤ c+z) :
    Credit N c z (w+v) (x+y+16) := by
  have he := Nat.mul_le_mul_right (w-1) hd
  rw [Nat.mul_sub_one,Nat.mul_sub_one] at he
  have h₁ := Nat.le_mul_of_pos_right d hw
  have h₂ := Nat.le_mul_of_pos_right c hw
  have ht : d*w+a+(c*v+b+1) ≤ c*(w+v)+z := by rw [Nat.mul_add];omega
  have hr := Nat.mul_le_mul_right (rate (N+(w+v))) ht
  unfold Credit
  apply le_trans _ hr
  rw [Nat.add_mul (d*w+a),← Nat.add_assoc N w v, Nat.add_assoc x y]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ (rate_mono (by omega))))
    (g.charge (z:=16) (by decide))

namespace EC
@[macro_inline] def thenTail {p : Code A B} {q : Code B C} (e : EC p d a)
    (f : EC q c b) (hp : AtLeast p 1) (hd : d ≤ c) (hc : d+a+b+1 ≤ c+z) :
    EC (.seq p q) c z where
  run h x := chain (e.run h x) (f.run h)
  ok := by
    intro K _ _ N h x y hx
    have h₁ := e.ok h hx
    have h₂ := f.ok h h₁.rep
    exact ⟨h₂.rep.mono (Nat.add_assoc ..).le,congrArg₂ max h₁.peak h₂.peak,
      h₁.paid.front h₂.paid (hp h _) hd hc⟩
  same := fun h g x => Same.chain (e.same h g x) (f.same h g)

@[macro_inline] def loopRun {p : Fin n → Code A A}
    (e : ∀ i, EC (p i) d a) (hp : ∀ i, AtLeast (p i) 1)
    (hc : d+a+1 ≤ c) : EC (Code.loop p (List.finRange n)) c 1 :=
  OnlineLocal.rangeLoop n (P:=fun l => EC (Code.loop p l) c 1)
    (fun _ => by rw [Code.loop];exact EC.arg)
    (fun i l ih => by
      rw [Code.loop]
      exact (e i).thenTail (ih ()) (hp i) (by omega) (by omega))

end EC
end Rank2.Online
