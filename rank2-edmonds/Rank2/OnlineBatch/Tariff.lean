import Rank2.Online.Meter

/-! A supplementary linear charge for ordinal and product headers.
The implementation may build index dictionaries eagerly, including
those used only for the types of the logical continuation. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {n m u k a b c d N w : ℕ} {A B : Wire} {I α : Type}

def headers (n : ℕ) := 1024*n

theorem Credit.headers (h : Credit N c a w u) (hn : n ≤ d*w+b) :
    Credit N (c+d) (a+b) w (u+Online.headers n) := by
  have r := rate_large (N+w)
  have z : Online.headers n ≤ (d*w+b)*rate (N+w) := by
    rw [Online.headers,Nat.mul_comm]
    exact Nat.mul_le_mul hn (by omega)
  unfold Credit
  apply (Nat.add_le_add h z).trans
  rw [← Nat.add_mul,Nat.add_mul c d]
  exact Nat.mul_le_mul_right _ (by omega)

@[macro_inline] def EC.headers {p : Code A B}
    (e : EC p c a) (n : ℕ) (h : AtLeast p m) (hn : n ≤ d*m+b) :
    EC p (c+d) (a+b) where
  run g x := tick (e.run g x) (Online.headers n)
  ok := by
    intro K _ _ N g x y hx
    have hs := e.ok g hx
    exact ⟨hs.rep,hs.peak,hs.paid.headers
      (hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h g y)) _))⟩
  same := fun g f x => (e.same g f x).tick _

@[macro_inline] def EF'.headers {p : Flow A B α} {v : I → α}
    (e : EF' p v c a) (n : ℕ) (h : Toll p m) (hn : n ≤ d*m+b) :
    EF' p v (c+d) (a+b) where
  run g x := tick (e.run g x) (Online.headers n)
  ok := by
    intro K _ _ N g x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := e.ok g hx
    exact ⟨z,w,ht,hr,hc.headers
      (hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.trace ht)) _))⟩
  same := fun g f x => (e.same g f x).tick _

@[macro_inline] def EF'.guardFee {p : Flow A B α} {v : I → α}
    (e : EF' p v c a) : EF' p v c (a+1) where
  run g x := tick (e.run g x)
  ok := by
    intro K _ _ N g x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := e.ok g hx
    exact ⟨z,w,ht,hr,hc.charge⟩
  same := fun g f x => (e.same g f x).tick _

end Rank2.Online
