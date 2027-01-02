import NR15.Root.HiAlone
import NR15.Root.HiSeal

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

theorem split_at (h : k < xs.length) :
    ∃ ys s zs, xs = ys ++ s :: zs ∧ zs.length = k := by
  induction xs with
  | nil => exact False.elim ((Nat.not_lt_zero k) h)
  | cons s xs ih =>
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|e
    · exact ⟨[],s,xs,rfl,rfl⟩
    obtain ⟨ys,t,zs,g,y⟩ := ih e
    exact ⟨s::ys,t,zs,by rw [g];rfl,y⟩

theorem qty_count (r : Read Tag 0 xs) (i : Fin n) :
    qty i xs = count f i xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at r
    rw [List.length_cons]
    by_cases p : i ∈ P xs.length
    · rw [qty_in ((r.1.area i).mp p),succ p,ih r.2]
    rw [qty_out (mt (r.1.area i).mpr p),equal p,ih r.2]

theorem closed_slot (w : Alone n f k) (h : Has Tag k u)
    (r : Has Tag l v) (p : l ≤ k+1) (q : Joins v u) : l = k :=
  w.solo _ r.valid p ((Set.ext r.area).trans (q.2.trans (Set.ext h.area).symm))
    (r.pin.trans ((congrArg (fun j => ((orderTag n f).axes j).val) q.1).trans h.pin.symm))

theorem held_away (w : Alone n f ys.length) (h : Has Tag ys.length u)
    (r : Read Tag 0 ys) : apart u ys := by
  rintro v zs rfl g
  rw [Read,Nat.zero_add] at r
  have := closed_slot w h r.1 (by rw [List.length_cons]; omega)
    ⟨g.1.symm,g.2.symm⟩
  simp at this

theorem held_above (w : Alone n f ys.length) (h : Has Tag ys.length u)
    (r : Read Tag 0 (xs ++ u::ys)) : separate xs u := by
  rintro v zs rfl g
  rw [List.append_assoc,List.singleton_append,read_append,Read,Nat.zero_add,List.length_cons] at r
  have := closed_slot w h r.2.1 (by simp) g
  simp at this

theorem ample (w : Alone n f k) (h : Has Tag k u) : ¬ Tiny u.domain := by
  rw [← show P k = u.domain from Set.ext h.area]
  exact w.thick

theorem qty_preserved (r : Read Tag 0 xs)
    (w : ∀ k < xs.length, i ∈ P k → Alone n f k) :
    qty i (cooked xs) = count f i xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at r
    have eq := ih r.2 (fun k h => w k (Nat.lt_succ_of_lt h))
    rw [List.length_cons]
    by_cases p : i ∈ P xs.length
    · have u := w _ (Nat.lt_succ_self _) p
      have h := ample u r.1
      rw [succ p,← eq,← qty_in ((r.1.area i).mp p)]
      have e : cooked (a::xs) = a::cooked xs := by
        simp only [cooked,divide (held_away u r.1 r.2)]
        simp [broad,tiny,h]
      rw [e]
    have m := mt (r.1.area i).mpr p
    rw [equal p,← eq]
    simp only [cooked,Fold.fold]
    generalize Fold.fold xs = zs
    cases zs with
    | nil =>
      rw [Fold.insert]
      by_cases v : Tiny a.domain <;> simp [broad,tiny,qty,v,m]
    | cons t ys =>
      rw [Fold.insert]
      split
      next e =>
        have h : i ∉ t.domain := e.2 ▸ m
        by_cases v : Tiny t.domain <;> simp [broad,tiny,qty,v,h,joined]
      by_cases v : Tiny a.domain <;> simp [broad,tiny,qty,v,m]

theorem same_item (h : Has Tag k u) (r : Has (orderTag n g) l u)
    (i : Fin n) : item f k i.val = item g l i.val := by
  have p : (f.2.1.2 k).1 = (g.2.1.2 l).1 := h.pin.trans r.pin.symm
  have t : (f.2.1.2 k).2.2.2.1 = (g.2.1.2 l).2.2.2.1 := h.time.trans r.time.symm
  have u₀ : f.2.2 k i.val = u.values i :=
    (rectangle_in f.2.2 h.valid i.isLt).symm.trans (congrFun h.row i)
  have v₀ : g.2.2 l i.val = u.values i :=
    (rectangle_in g.2.2 r.valid i.isLt).symm.trans (congrFun r.row i)
  simp only [item,p,t,u₀,v₀]

end Logbook
end NR15.Root.High
