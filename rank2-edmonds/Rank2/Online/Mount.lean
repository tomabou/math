import Rank2.Online.Bounds

/-! Returning through a nested stack incurs projection or pairing
ticks. Reserve those ticks at entry to each nonempty iteration. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {I J α β : Type} {a b c d N r s u v k : ℕ}

theorem Credit.mount (h : Credit N c a r u) (g : Credit (N+r) d k s v)
    (hr : 1 ≤ r) (hc : c+a+k+1 ≤ d+b) (hd : c ≤ d) :
    Credit N d b (r+s) (u+v+16) := by
  have he := Nat.mul_le_mul_left (c*r+(a+1)) (rate_mono
    (show N+r ≤ N+(r+s) by omega))
  have hv := (h.charge (z:=16) (by decide)).trans he
  unfold Credit at g ⊢
  rw [Nat.add_assoc N] at g
  rw [Nat.add_right_comm]
  refine (Nat.add_le_add hv g).trans ?_
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add]
  have hc' : c*r+d ≤ d*r+c := by
    have hp := Nat.mul_le_mul_right (r-1) hd
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at hp
    have hm : c ≤ c*r := Nat.le_mul_of_pos_right _ hr
    have hm' : d ≤ d*r := Nat.le_mul_of_pos_right _ hr
    omega
  omega

namespace EF'
variable {p : Flow A B α} {f : α → Flow B C β} {view : I → α} {out : J → β}

@[macro_inline] def mount (e : EF' p view c a) (t : ∀ i, EF' (f (view i)) out d k)
    (hp : AtLeast p.finish 1) (hc : c+a+k+1 ≤ d+b) (hd : c ≤ d) :
    EF' (p.bind f) out d b where
  run h x := chain (e.run h x) (fun v => (t v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hv⟩ := e.ok h hx
    obtain ⟨z,w,ht',hr',hv'⟩ := (t (e.run h x).val.1).ok h hr
    have hn := hp h y
    rw [ht.finish] at hn
    exact ⟨z,u+w,ht.bind ht',hr'.mono (by omega),hv.mount hv' hn hc hd⟩
  same := fun h g x => (e.same h g x).chain fun v => (t v.1).same h g v.2

end EF'
end Rank2.Online
