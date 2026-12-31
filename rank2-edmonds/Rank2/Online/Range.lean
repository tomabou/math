import Rank2.Online.Prepare

/-! Supplying either a complete finite range or the ordered list of
a subset. The equality proof passed to the body is erased. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α : Type} {A B : Wire} {N n a b c d w x y : ℕ}

namespace EC
@[macro_inline] def prepareEq {p : Code A B} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EC p c a) (hp : AtLeast p n) :
    EC p (c+d) (a+d+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have ht := (e _ he).ok h hx
    exact ⟨ht.rep,by simp only [hz,Nat.zero_max,ht.peak],ht.paid.prepare (hp h y) hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

end EC

namespace EF'
@[macro_inline] def prepareEq {view : J → α} {p : Flow A B α} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EF' p view c a) (hp : Toll p n) :
    EF' p view (c+d) (a+d+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := (e _ he).ok h hx
    simp only [hz,Nat.zero_max]
    exact ⟨z,w,ht,hr,hc.prepare (hp.trace ht) hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

end EF'

variable [Address I]

theorem orderedRun_fee (s : Finset I) : (orderedRun s).work ≤ listCost 1 s.card := by
  apply (orderedRun_ok s).2.1.trans
  rw [listCost,Nat.one_mul,Nat.mul_succ (512*_),Nat.mul_assoc 512,Nat.mul_assoc 256]
  have h : 1 ≤ limit s.card := by unfold limit;omega
  omega

theorem listing_fee [Listing I] [Fintype I] :
    (Listing.make (I:=I) ()).work ≤ listCost (Listing.fee I) (Fintype.card I) := by
  rw [← Listing.length]
  exact Listing.work

namespace EC
variable {p : Code A B}

@[macro_inline] def subset (s : Finset I)
    (e : ∀ l, l=ordered s → EC p c a) (hp : AtLeast p s.card) :
    EC p (c+1) (a+1+1) :=
  prepareEq (fun _ => orderedRun s) (orderedRun_ok s).1 (orderedRun_fee s)
    (orderedRun_ok s).2.2 e hp

@[macro_inline] def enumerate [Listing I] [Fintype I]
    (e : ∀ l, l=ordered (Finset.univ : Finset I) → EC p c a) (hp : AtLeast p (Fintype.card I)) :
    EC p (c+Listing.fee I) (a+Listing.fee I+1) :=
  prepareEq Listing.make Listing.order listing_fee Listing.peak e hp

end EC

namespace EF'
variable {view : J → α} {p : Flow A B α}

@[macro_inline] def subset (s : Finset I)
    (e : ∀ l, l=ordered s → EF' p view c a) (hp : Toll p s.card) :
    EF' p view (c+1) (a+1+1) :=
  prepareEq (fun _ => orderedRun s) (orderedRun_ok s).1 (orderedRun_fee s)
    (orderedRun_ok s).2.2 e hp

@[macro_inline] def enumerate [Listing I] [Fintype I]
    (e : ∀ l, l=ordered (Finset.univ : Finset I) → EF' p view c a)
    (hp : Toll p (Fintype.card I)) :
    EF' p view (c+Listing.fee I) (a+Listing.fee I+1) :=
  prepareEq Listing.make Listing.order listing_fee Listing.peak e hp

end EF'
end Rank2.Online
