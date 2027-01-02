import NR15.Tier.PmState
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}


namespace Stage
variable (x : Stage F)

def card (b : Bool) (i : ℕ) : Card :=
  ((b,x.raw.2.1 i,false),x.r.1 i,x.r.2.1 i,false,0)

def finalCard (i : ℕ) : Card :=
  let p := decide (x.head = i)
  let fee := if p then x.r.2.1 i
    else x.r.2.1 i + (x.atTime (x.entered i) - x.atTime x.base)
  ((true,x.raw.2.1 i,true),x.head,fee,p,0)

def cuts : Strip Card :=
  ((x.width,x.length),x.entered,tab bare x.width (x.card false),
    tab bare x.width (x.card true),tab bare x.width x.finalCard)

def clockCard (t : ℕ) : Card :=
  ((false,false,false),0,x.atTime t-x.atTime x.base,false,0)

def images (t : ℕ) : Mem Card :=
  store (launch x.cuts t) x.width (x.clockCard t)

end Stage

namespace Certified
variable (v : Certified h g (beginAt u j.val) rack)
include v

theorem image_read (o : Covers u j w) (i : Fin n) :
    let x := stage u M j rack
    x.images w.val i.val =
      if enter u j.val i.val < w.val then x.finalCard i.val
      else x.card (active u w.val i.val) i.val := by
  let x := stage u M j rack
  have t : w.val < x.cuts.1.2 := w.isLt
  have l : i.val < x.width := i.isLt.trans_eq h.width.symm
  change x.images w.val i.val = _
  rw [Stage.images,store_other _ _ l.ne,launch_read (r:=x.cuts) l t]
  change (if x.entered i.val = w.val then tab bare x.width (x.card true) i.val
    else if x.entered i.val < w.val then tab bare x.width x.finalCard i.val
    else tab bare x.width (x.card false) i.val) = _
  rw [tab_in _ _ l,tab_in _ _ l,tab_in _ _ l,show x.entered i.val = _ from at_enter h j i]
  have f := (entrance g h.width j i).2.2 w.val o.1 o.2
  rcases lt_trichotomy (enter u j.val i.val) w.val with e|e|e
  · rw [ite_eq_left e,ite_eq_right e.ne,ite_eq_left e]
  · simp only [e,ite_true,lt_self_iff_false,ite_false,f.mpr e.le];rfl
  · have ne := Bool.eq_false_iff.mpr (mt f.mp e.not_ge)
    rw [ite_eq_right e.ne',ite_eq_right e.not_gt,ne,ite_eq_right e.not_gt]

theorem live_card (o : Covers u j w) (i : Fin n) :
    ((stage u M j rack).images w.val i.val).1.1 = active u w.val i.val := by
  rw [v.image_read o i]
  split
  · next a => exact ((entrance g h.width j i).2.2 w.val o.1 o.2 |>.mpr a.le).symm
  rfl

theorem lit_card (o : Covers u j w) (i : Fin n) :
    ((stage u M j rack).images w.val i.val).1.2.1 = color u i := by
  rw [v.image_read o i]
  split <;> rfl

theorem holder (o : Covers u j w) (i : Fin n) :
    ((stage u M j rack).images w.val i.val).2.1 = mark u w.val i := by
  rw [v.image_read o i,end_label h g j i o.1 (o.2.trans (Nat.le_succ _))]
  split
  · exact at_head j
  exact v.labels i

theorem card_fee (o : Covers u j w) (i : Fin n) :
    Packing.costAt n ((stage u M j rack).images w.val) i.val = payline u w.val i := by
  let x := stage u M j rack
  have clockCard : (x.images w.val n).2.2.1 =
      stampAt u w.val - stampAt u (beginAt u j.val) := by
    rw [Stage.images,show x.width = n from h.width,store_same,Stage.clockCard,
      show x.base = beginAt u j.val from at_base _]
    rfl
  unfold Packing.costAt
  dsimp only
  rw [v.image_read o i,end_price h g j i o.1 (o.2.trans (Nat.le_succ _)),delta]
  split
  · next e =>
    rw [min_eq_right e.le]
    have y : ((stage u M j rack).images w.val n).2.2.1 = _ := clockCard
    simp only [Stage.finalCard,at_head,at_base,at_enter h,y,ite_true,decide_eq_true_eq]
    change (if leader u j.val = i.val then
      (if leader u j.val = i.val then rack.2.1 i.val else rack.2.1 i.val +
        (stampAt u (enter u j.val i.val)-stampAt u (beginAt u j.val))) + _
      else (if leader u j.val = i.val then rack.2.1 i.val else rack.2.1 i.val +
        (stampAt u (enter u j.val i.val)-stampAt u (beginAt u j.val))) - _) = _
    rw [v.prices]
    by_cases p : leader u j.val = i.val
    · simp only [ite_eq_left p,leader_active h g j i p]
    simp only [ite_eq_right p]
    omega
  next e =>
    rw [min_eq_left (le_of_not_gt e),sub_self,add_zero,sub_zero,ite_self]
    exact v.prices _

end Certified
end Segments
end Fast
end NR53.Recovery.Mid.Fir
