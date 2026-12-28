import GMP.Direct.Plan
import GMP.Near.Fixed.Tables

/-!
# A fixed set of admissible rows for the current date

Zero denotes a pending row. One denotes an initially empty position.
Deleting a row on date t writes t+2. The guard remains true until the
next date so the coordinates of a row never have to change inside
an epoch.
-/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack

namespace Stamp
open GMP.Near.Fixed
open GMP.Shell (Meta)

variable {N : ℕ} {a₀ : Array Meta} {u v : Front (Fin N)} {i l : Fin N}
  {guard : Fin N → Bool} {epoch : ℕ}

abbrev Store := ℕ × Array ℕ

variable {x : Store}

def value (z : Store × ℕ) := (z.1.2[z.2]?).getD 1

def seen (z : Store × ℕ) := decide (value z = 0) || decide (value z = z.1.1+2)

def seenCode : Formula Bit seen := by
  unfold seen value
  fixed_formula

structure Fits (u : Front (Fin N)) (x : Store) : Prop where
  size : x.2.size = N
  active : ∀ i : Fin N, (value (x,i.val) = 0 ↔ u.keep i = true)
  upper : ∀ i : Fin N, value (x,i.val) ≤ x.1+2

def Same (guard : Fin N → Bool) (x : Store) :=
  ∀ i : Fin N, seen (x,i.val) = guard i

theorem Fits.kept (ok : Fits u x) (exact : Same guard x)
    (live : u.keep i = true) : guard i = true := by
  rw [← exact i]
  simp [seen,(ok.active i).mpr live]

theorem Fits.swap (ok : Fits u x) (eq : u.keep = v.keep) : Fits v x :=
  ⟨ok.size,fun i => by rw [← eq]; exact ok.active i,ok.upper⟩

def erase (z : Store × ℕ) : Run Store :=
  Cost.bind (Cost.add z.1.1 2) fun t =>
    GMP.Reduction.ArrayCode.keep z.1.1 (Cost.write z.1.2 z.2 t)

theorem erase_checked : Checked Bit erase := by
  have upd : Checked Bit (fun v : (Store × ℕ) × ℕ =>
      GMP.Reduction.ArrayCode.keep v.1.1.1 (Cost.write v.1.1.2 v.1.2 v.2)) :=
    editKeep (by certify_cost) (by certify_cost) (by certify_cost)
  exact Checked.bind (p := fun z : Store × ℕ => Cost.add z.1.1 2) (by certify_cost) upd

theorem erase_cost (z : Store × ℕ) : (erase z).2 = 3 := rfl

def next (x : Store) : Run Store :=
  Cost.bind (Cost.add x.1 1) fun t => ret (t,x.2)

theorem next_checked : Checked Bit next := by certify_cost

theorem next_cost (x : Store) : (next x).2 = 2 := rfl

theorem Fits.next (ok : Fits u x) : Fits u (Stamp.next x).1 ∧ Same u.keep (Stamp.next x).1 := by
  refine ⟨⟨ok.size,ok.active,fun i => ?_⟩,?_⟩
  · change value (x,i.val) ≤ x.1+1+2
    have := ok.upper i
    omega
  intro i
  have := ok.upper i
  change (decide (value (x,i.val) = 0) || decide (value (x,i.val) = x.1+1+2)) = u.keep i
  simp only [show value (x,i.val) ≠ x.1+1+2 by omega,decide_false,Bool.or_false]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ok.active i

end Stamp
end GMP.Direct
