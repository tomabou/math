import Rank2.OnlineBatch.Fill

/-! Execute a whole address sweep and return its persistent result map. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A : Wire} {I J α : Type} [Fintype I] [Address I] [Listing I] [DecidableEq I]
  {p : I → Flow A A α} {f : J → α} {a c k : ℕ}

namespace EF'

@[macro_inline] def everyLoad {d : I → α}
    (u : Unit → Run (Slots I J)) (hv : Slots.view f (u ()).val=d)
    (hw : (u ()).work ≤ listCost k (Fintype.card I)) (hz : (u ()).peak=0)
    (e : ∀ i, EF' (p i) f c a) (hc : a+1 ≤ c := by decide) :
    EF' (Flow.everyAll p d) (Slots.view f)
      (c+Listing.fee I+k) (1+Listing.fee I+1+k+1) where
  run h x := chain (u ()) fun d =>
    chain (Listing.make ()) fun l => Slots.fill d (fun i => (e i).run h) l x
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hl,hb⟩ :=
      Slots.fill_ok (u ()).val e hc (Listing.make ()).val h hx
    rw [Listing.length] at hl
    have hs := hb (N+w) le_rfl (by omega)
    rw [hv,Listing.order] at ht
    refine ⟨z,w,?_,hr,?_⟩
    · simpa only [Flow.everyAll,chain,hz,Listing.peak,Nat.zero_max,Listing.order] using ht
    · exact (Credit.prepare (a:=1) (c:=c) hs hl listing_fee).prepare hl hw
  same := fun h g x => Same.chain ⟨rfl,rfl⟩ fun d =>
    Same.chain ⟨rfl,rfl⟩ fun l => Slots.fill_same d (fun i => (e i).same h g) l x

@[macro_inline] def everyFrom (d : Slots I J)
    (e : ∀ i, EF' (p i) f (c-Listing.fee I) a)
    (hc : a+1+Listing.fee I ≤ c := by decide) :
    EF' (Flow.everyAll p (Slots.view f d)) (Slots.view f) c (1+Listing.fee I+1+1) :=
  (everyLoad (f:=f) (k:=0) (fun _ => .pure d) rfl (Nat.zero_le _) rfl e (by omega)).mono
    (by omega) le_rfl

@[macro_inline] def everyConst (j : J)
    (e : ∀ i, EF' (p i) f (c-Listing.fee I-(Listing.fee I+1+1)) a)
    (hc : a+1+Listing.fee I+(Listing.fee I+1+1) ≤ c := by decide) :
    EF' (Flow.everyAll p (fun _ => f j)) (Slots.view f) c
      (1+Listing.fee I+1+(Listing.fee I+1+1)+1) :=
  (everyLoad (f:=f) (fun _ => Slots.blank I j) (Slots.view_blank j f)
    (Slots.blank_work j) (Slots.blank_peak j) e (by omega)).mono (by omega) le_rfl

end EF'

@[macro_inline] def EF.everyConst (j : α)
    (e : ∀ i, EF (p i) (c-Listing.fee I-(Listing.fee I+1+1)) a)
    (hc : a+1+Listing.fee I+(Listing.fee I+1+1) ≤ c := by decide) :
    EF' (Flow.everyAll p (fun _ => j)) (Slots.view id) c
      (1+Listing.fee I+1+(Listing.fee I+1+1)+1) :=
  EF'.everyConst (f:=id) j e hc

end Rank2.Online
