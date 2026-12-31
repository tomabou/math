import Rank2.Online.Flow

/-! Permit a bounded, concrete preprocessing run before selecting
a continuation. For example, a scope may carry an address dictionary
larger than the current wire store. Its logarithmic read cost is charged
as additional local work. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α : Type} {A B : Wire} {a b c N r u v : ℕ}

theorem Credit.prepend (h : Credit N c a r u) (hv : v ≤ b*16384) :
    Credit N c (b+a+1) r (v+u+16) := by
  have hs : Credit N c (b+a) r (v+u) := by
    unfold Credit
    rw [show c*r+(b+a) = b+(c*r+a) by omega,Nat.add_mul]
    exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_left _ (rate_large _))) h
  exact hs.charge (by decide)

namespace EC
@[macro_inline] def fetch {p : Code A B} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ b*16384) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EC p c a) : EC p c (b+a+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have ht := (e _ he).ok h hx
    exact ⟨ht.rep,by simp only [hz,Nat.zero_max,ht.peak],ht.paid.prepend hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

end EC

namespace EF'
@[macro_inline] def fetch {view : J → α} {p : Flow A B α} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ b*16384) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EF' p view c a) : EF' p view c (b+a+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := (e _ he).ok h hx
    simp only [hz,Nat.zero_max]
    exact ⟨z,w,ht,hr,hc.prepend hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

end EF'

theorem Store.prepaid (t : Store I J) (i : I) (h : t.tree.depth ≤ limit N) :
    (t.read i).work ≤ limit N * 16384 :=
  (rate_read t i h).trans (by unfold rate;omega)

end Rank2.Online
