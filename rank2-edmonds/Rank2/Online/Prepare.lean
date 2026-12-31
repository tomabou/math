import Rank2.Online.Meter
import Rank2.Online.Subset

/-! Pay for constructing a control value before running the selected body.
The source lower bound is independent of the input data. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α : Type} {A B : Wire} {N n a b c d w x y : ℕ}

namespace Credit

theorem absorb (h : Credit N c a w x) (hn : n ≤ w) (ha : a ≤ b+d*n) :
    Credit N (c+d) b w x := by
  have hd := Nat.mul_le_mul_left d hn
  exact h.extend (by rw [Nat.add_mul];omega) le_rfl

theorem prepare (h : Credit N c a w x) (hn : n ≤ w) (hy : y ≤ listCost d n) :
    Credit N (c+d) (a+d+1) w (y+x+16) := by
  have hb := hy.trans (listCost_rate (b:=d) (show n ≤ N+w by omega))
  have hd := Nat.mul_le_mul_left d hn
  have hs : Credit N (c+d) (a+d) w (y+x) := by
    unfold Credit at *
    apply (Nat.add_le_add hb h).trans
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul c,Nat.mul_succ d]
    omega
  exact hs.charge (by decide)

end Credit

namespace EC

@[macro_inline] def absorb {p : Code A B} (e : EC p c a)
    (hp : AtLeast p n) (ha : a ≤ b+d*n) : EC p (c+d) b where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    exact ⟨ht.rep,ht.peak,ht.paid.absorb (hp h y) ha⟩
  same := e.same

@[macro_inline] def prepare {p : I → Code A B} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak=0)
    (e : ∀ j, EC (p j) c a) (hp : AtLeast (p i) n) :
    EC (p i) (c+d) (a+d+1) where
  run h x := chain (t ()) (fun j => (e j).run h x)
  ok := by
    intro K _ _ N h x y hx
    subst i
    simp only [chain,hz,Nat.zero_max]
    have ht := (e (t ()).val).ok h hx
    exact ⟨ht.rep,ht.peak,ht.paid.prepare (hp h y) hw⟩
  same := fun h g x => Same.chain ⟨rfl,rfl⟩ (fun j => (e j).same h g x)

end EC

namespace EF'
variable {view : J → α}

@[macro_inline] def absorb {p : Flow A B α} (e : EF' p view c a)
    (hp : Toll p n) (ha : a ≤ b+d*n) : EF' p view (c+d) b where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := e.ok h hx
    exact ⟨z,w,ht,hr,hc.absorb (hp.trace ht) ha⟩
  same := e.same

@[macro_inline] def prepare {p : I → Flow A B α} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak=0)
    (e : ∀ j, EF' (p j) view c a) (hp : Toll (p i) n) :
    EF' (p i) view (c+d) (a+d+1) where
  run h x := chain (t ()) (fun j => (e j).run h x)
  ok := by
    intro K _ _ N h x y hx
    subst i
    simp only [chain,hz,Nat.zero_max]
    obtain ⟨z,w,ht,hr,hc⟩ := (e (t ()).val).ok h hx
    exact ⟨z,w,ht,hr,hc.prepare (hp.trace ht) hw⟩
  same := fun h g x => Same.chain ⟨rfl,rfl⟩ (fun j => (e j).same h g x)

end EF'
end Rank2.Online
