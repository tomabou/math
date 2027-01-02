import NR15.Root.HiAtlas
import NR15.Ridge.Stripe
import NR53.LevelTrunk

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

theorem label_eq (x : Cabinet F) (d : ℕ) (i : Fin n) :
    tip (deck n x) d i = Level.head x i d := by cases d <;> rfl

theorem zone_eq (h : Level.Sound n x) (d : ℕ) (i : Fin n) :
    zone (deck n x) d i = Level.cell x d (tip (deck n x) d i) := by
  ext j
  simp only [zone,Level.cell,Set.mem_setOf_eq]
  constructor
  · rintro ⟨l,g⟩
    exact ⟨l,(Level.head_eq h (i:=j) l).symm.trans (congrArg Fin.val ((label_eq ..).symm.trans g))⟩
  rintro ⟨l,g⟩
  exact ⟨l,Fin.ext (by rw [label_eq,Level.head_eq h l,g])⟩

namespace Catalog
variable (c : Catalog n x f) (h : Level.Sound n x)
include c h

theorem index (d : k < U) (r : i ∈ P k) :
    (f.2.1.2 k).1 = (tip (deck n x) (above f i U k) i).val := by
  rw [label_eq,Level.head_eq h (c.bound d r).le,c.position d r]

theorem area (d : k < U) (r : i ∈ P k) :
    P k = zone (deck n x) (above f i U k) i := by
  rw [zone_eq h]
  exact c.group h.own h.order d r (c.index h d r)

omit h in
theorem data (d : k < U) (r : i ∈ P k) :
    (item f k i.val).2 =
      (duration (x.2 i.val) (above f i U k),coeff (deck n x) (above f i U k) i) := by
  rw [c.value d r]
  have b : count f i k + 1 + above f i U k = (x.2 i.val).2.1 :=
    (up r d).trans (c.height i)
  unfold coeff
  generalize above f i U k = t at b ⊢
  have q : (x.2 i.val).2.1-(t+1) = count f i k := by omega
  change _ = (_,(cell (x.2 i.val) t).2.2.1)
  rw [cell,q]
  cases t with
  | zero =>
    rw [shaft,ite_eq_left (by omega),ite_eq_left (by omega),duration]
  | succ t =>
    have z : count f i k + 1 ≠ (x.2 i.val).2.1 := by omega
    rw [shaft,ite_eq_right z,ite_eq_right z,duration,cell,show (x.2 i.val).2.1 - (t+1) =
      count f i k+1 by omega]

end Catalog
end Logbook
end NR15.Root.High
