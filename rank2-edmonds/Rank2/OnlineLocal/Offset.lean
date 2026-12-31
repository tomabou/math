import Rank2.OnlineLocal.Compose

/-! A leading step can pay for extra bookkeeping carried out after
the recursive call. This handles post-order traversal and list
reconstruction without charging a size-dependent fee up front. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {I J α β : Type} {N c a d b r u v w z : ℕ}

theorem Credit.offset (h : Credit N d a w u) (g : Credit (N+w) c r z v)
    (hw : 1 ≤ w) (hc : d+a+r+1 ≤ c+b) (hd : d ≤ c) :
    Credit N c b (w+z) (u+v+16) := by
  have hx : u ≤ (d*w+a)*rate (N+(w+z)) :=
    h.trans (Nat.mul_le_mul_left _ (rate_mono (by omega)))
  have hy : v ≤ (c*z+r)*rate (N+(w+z)) := by
    rw [← Nat.add_assoc];exact g
  have ht : 16 ≤ 1*rate (N+(w+z)) := by
    rw [Nat.one_mul];exact le_trans (by decide) (rate_large _)
  apply (Nat.add_le_add (Nat.add_le_add hx hy) ht).trans
  rw [←Nat.add_mul,←Nat.add_mul,Nat.mul_add c]
  apply Nat.mul_le_mul_right
  have hs := Nat.le_mul_of_pos_right (c-d) hw
  rw [Nat.sub_mul] at hs
  have hle := Nat.mul_le_mul_right w hd
  omega

namespace EF'
variable {p : Flow A B α} {view : I → α} {out : J → β}

@[macro_inline] def offset {f : α → Flow B C β} (e : EF' p view d a)
    (k : ∀ i, EF' (f (view i)) out c r) (hw : Pays p 1)
    (hc : d+a+r+1 ≤ c+b) (hd : d ≤ c) : EF' (p.bind f) out c b where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hp⟩ := e.ok h hx
    obtain ⟨t,v,ht',hr',hp'⟩ := (k (e.run h x).val.1).ok h hr
    have hu := hw K h y
    rw [ht.finish] at hu
    exact ⟨t,u+v,ht.bind ht',hr'.mono (by omega),hp.offset hp' hu hc hd⟩
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

end EF'
end Rank2.Online
