import NR15.Root.HiStored
import NR53.PeelArchive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {u v : Slip F (Fin n)} {xs ys zs : List (Slip F (Fin n))}

local notation "Tag" => orderTag n f

variable {f' : Replace.Packet F}

theorem shrink (r : Reduce.Peel.Trace n f g) (i : Fin n) :
    count g i V ≤ count f i U := by
  obtain ⟨xs,⟨e,h⟩,u,v⟩ := r
  change Read (orderTag n g) 0 (cooked xs) at v
  change V = (cooked xs).length at u
  rw [e,u,← qty_count h,← qty_count v]
  exact qty_le i _

theorem trail (r : Reduce.Peel.Trace n f g) (z : k < U) (p : Alone n f k)
    (d : ∀ i ∈ P k, ∀ a < k, i ∈ P a → Alone n f a) :
    ∃ l, Coupled n f g k l := by
  obtain ⟨xs,⟨e,h⟩,u,v⟩ := r
  change Read (orderTag n g) 0 (cooked xs) at v
  obtain ⟨as,s,bs,rfl,rfl⟩ := split_at (z.trans_eq e)
  have q := (read_append.mp h).2
  rw [Read,Nat.zero_add] at q
  obtain ⟨rs,t⟩ := sealed_row (held_away p q.1 q.2) (held_above p q.1 h) (ample p q.1)
  rw [t,read_append,Read,zero_add (cooked bs).length] at v
  refine ⟨_,z,v.2.1.valid,(Set.ext q.1.area).trans (Set.ext v.2.1.area).symm,
    fun i m => ?_,fun i _ => same_item q.1 v.2.1 i⟩
  exact (qty_preserved q.2 (d i m)).symm.trans (qty_count v.2.2 i)

theorem Coupled.trans (p : Coupled n f g k l) (r : Coupled n g f' l b) :
    Coupled n f f' k b :=
  ⟨p.left,r.right,p.area.trans r.area,fun i m => (p.count i m).trans (r.count i (p.mem.mp m)),
    fun i m => (p.data i m).trans (r.data i (p.mem.mp m))⟩

theorem Shadow.erase (h : Shadow n f g d) (t : Thick n f) (w : Distinct n f)
    (r : Reduce.Peel.Trace n g f') (y : Marked n f' f'.1) :
    Shadow n f f' (d+1) := by
  refine ⟨h.old,y,?_⟩
  intro k p
  obtain ⟨l,q⟩ := h.saved k p.pred
  have u : l ∈ Used n f g (d+1) := ⟨k,p,q⟩
  obtain ⟨b,z⟩ := trail r q.right (h.alone t w u)
    (fun _ m _ e y => h.alone t w (h.below u m e.le y))
  exact ⟨b,q.trans z⟩

end Logbook
end NR15.Root.High
