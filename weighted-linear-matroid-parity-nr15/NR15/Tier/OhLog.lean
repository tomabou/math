import NR15.Tier.OgMatch
import NR15.Tier.ObRoute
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
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}


def occupied (t : ℕ) := {i | i < 2*t}
def pageAddress {L : ℕ} (w : Fin L) := 2*w.val
def leafPtr (a : Fin n) : Pointer := (false,a.val,0)

namespace Schedule
variable (q : Schedule n u k)

def ptr (w : Fin u.1.2.1) : Pointer :=
  if q.base w = w then (true,pageAddress w,0) else (true,pageAddress w+1,1)
def redirect (w x : Fin u.1.2.1) : Pointer :=
  if q.band x = q.band w then q.ptr (q.base w) else q.ptr x
def side (w : Fin u.1.2.1) := q.forest (some (q.index w))
def baseSide (w : Fin u.1.2.1) := q.forest (some (lo (q.band w)))
def tailSide (w : Fin u.1.2.1) := q.forest (some (hi (q.band w)))
def follows (w x : Fin u.1.2.1) := q.forest (some (q.link w x))
def target (d : Option (Fin u.1.2.1)) := d.map q.side
def ref (w : Fin u.1.2.1) (d : Option (Fin u.1.2.1)) := d.map (fun x => q.follows w x)

theorem side_low (e : q.base w = w) : q.side w = q.baseSide w := by
  rw [side,index,ite_eq_left e];rfl

theorem side_high (e : q.base w ≠ w) : q.side w = q.tailSide w := by
  rw [side,index,ite_eq_right e];rfl

theorem prior (e : q.band x = q.band w) : q.follows w x = q.baseSide w := by
  rw [follows,link,ite_eq_left e,e];rfl

theorem other (e : q.band x ≠ q.band w) : q.follows w x = q.side x := by
  rw [follows,link,ite_eq_right e];rfl

theorem low_ptr (e : q.base w = w) : q.ptr w = (true,pageAddress w,0) := ite_eq_left e

theorem high_ptr (e : q.base w ≠ w) : q.ptr w = (true,pageAddress w+1,1) := ite_eq_right e

theorem minlow (w : Fin u.1.2.1) : q.base (q.base w) = q.base w := by
  rw [base,base_id];rfl

end Schedule

structure Snapshot (q : Schedule n u k) (w : Fin u.1.2.1)
    (C : Mem Card) (l : Mem Pointer) (v : Mem F) : Prop where
  used : ∀ i : Fin n, (C i.val).1.1 = active u w.val i.val
  lit : ∀ i : Fin n, (C i.val).1.2.1 = color u i
  owner : ∀ i : Fin n, (C i.val).2.1 = mark u w.val i
  price : ∀ i : Fin n, Packing.costAt n C i.val = payline u w.val i
  col : ∀ i ∈ field n u w, v i.val = column u w.val (run u w.val) i.val
  terminal : ∀ i : Fin n, slot u w.val i = leafPtr i → l i.val = leafPtr i
  stored : ∀ (i : Fin n) (x : Fin u.1.2.1),
    slot u w.val i = (true,x.val,0) → l i.val = q.redirect w x

structure Saved (q : Schedule n u k) (β : Recovery.Book F) (y : Fin u.1.2.1 → Mem Selector) : Prop where
  page : ∀ w : Fin u.1.2.1, ∃ C l v, Snapshot q w C l v ∧
    β (pageAddress w) = Packing.storeSeed
      (Packing.seed n (chief u w.val) (pivot u w.val) C u.2.2.2.2 v l)
  header : ∀ w, q.base w ≠ w → β (pageAddress w+1) = Packing.junction F n (y w)
  added : ∀ w x : Fin u.1.2.1, w.val = x.val+1 → q.band x = q.band w → ∀ i ∈ field n u w,
    q.base x = x ∨ i ∉ field n u x → y w i.val = (w.val,pageAddress w)
  kept : ∀ w x : Fin u.1.2.1, w.val = x.val+1 → q.band x = q.band w → q.base x ≠ x →
    ∀ i ∈ field n u x, y w i.val = y x i.val

theorem occupied_mono (e : t ≤ p) : occupied t ⊆ occupied p := by
  intro i v
  exact lt_of_lt_of_le v (Nat.mul_le_mul_left 2 e)

theorem prior_page {a : Argument F} {B : Recovery.Book F}
    (e : Set.EqOn B (route a).1.2.2 (occupied (t+1)))
    (z : (route a).1.2.1.2.1 = 2*t) :
    Set.EqOn B (arrive a).1.2.2 (occupied t) :=
  (e.mono (occupied_mono (Nat.le_succ _))).trans
    (Packing.before_load (a:=route a) (W:=occupied t) (by rw [z];exact lt_irrefl (2*t)))

theorem record_ready {a : Argument F}
    (g : Saved q β Y)
    (e : Set.EqOn β (route a).1.2.2 (occupied (w.val+1)))
    (z : (route a).1.2.1.2.1 = pageAddress w) :
    ∃ C l v, Snapshot q w C l v ∧
      Book.page (route a) = Packing.storeSeed
        (Packing.seed n (chief u w.val) (pivot u w.val) C u.2.2.2.2 v l) := by
  obtain ⟨C,l,v,d,b⟩ := g.page w
  unfold Book.page
  rw [z]
  exact ⟨C,l,v,d,(e (show pageAddress w < 2*(w.val+1) by unfold pageAddress; omega)).symm.trans b⟩

end Fast
end NR53.Recovery.Mid.Fir
