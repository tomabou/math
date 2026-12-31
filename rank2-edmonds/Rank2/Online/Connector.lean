import Rank2.Online.Range

/-! A nonempty source fragment can absorb a continuation-call tick.
This prevents accumulating an additive allowance at every loop iteration. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α β : Type} {A B C : Wire} {N n a b c d w x : ℕ}

theorem Credit.toll (h : Credit N d a w x) (hn : n ≤ w)
    (hd : d ≤ c) (ha : a+1 ≤ (c-d)*n) :
    Credit N c 0 w (x+16) := by
  have ht := (h.charge (show 16 ≤ 16384 by decide)).absorb (b:=0) (d:=c-d) hn (by omega)
  rwa [Nat.add_sub_of_le hd] at ht

namespace EF'
variable {view : I → α} {out : J → β} {p : Flow A B α} {f : α → Flow B C β}

@[macro_inline] def bindLeft (e : EF' p view d a)
    (k : ∀ i, EF' (f (view i)) out c b) (ht : Toll p n)
    (hd : d ≤ c := by decide) (ha : a+1 ≤ (c-d)*n := by decide) :
    EF' (p.bind f) out c b where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,he,hr,hc⟩ := e.ok h hx
    obtain ⟨t,v,hf,hr',hc'⟩ := (k (e.run h x).val.1).ok h hr
    refine ⟨t,u+v,he.bind hf,hr'.mono (by omega),?_⟩
    have hp := (hc.toll (ht.trace he) hd ha).plus hc' le_rfl
    rw [Nat.zero_add,Nat.add_right_comm _ 16] at hp
    exact hp
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

@[macro_inline] def bindRight (e : EF' p view c a)
    (k : ∀ i, EF' (f (view i)) out d b) (ht : ∀ i, Toll (f (view i)) n)
    (hd : d ≤ c := by decide) (hb : b+1 ≤ (c-d)*n := by decide) :
    EF' (p.bind f) out c a where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,he,hr,hc⟩ := e.ok h hx
    obtain ⟨t,v,hf,hr',hc'⟩ := (k (e.run h x).val.1).ok h hr
    refine ⟨t,u+v,he.bind hf,hr'.mono (by omega),?_⟩
    have hp := hc.plus (hc'.toll (Toll.trace (ht _) hf) hd hb) le_rfl
    rw [Nat.add_zero,← Nat.add_assoc] at hp
    exact hp
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

end EF'
end Rank2.Online
