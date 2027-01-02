import NR15.Cedar.Path
import NR53.LevelCells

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

def shaft (p : Pile F) (h k : ℕ) : Entry F :=
  (if k+1 = p.2.1 then h else (p.2.2 (k+1)).2.1,
   if k+1 = p.2.1 then p.1 else (p.2.2 (k+1)).1,
   (p.2.2 k).2.2.1)

theorem length (p : Pile F) (k : ℕ) : (path p k).length = p.2.1 := by
  suffices ∀ t, (trace p k t).length = t from this _
  intro t
  induction t generalizing p k with
  | zero => rfl
  | succ t ih => rw [trace,List.length_cons,ih]

theorem peek (h : k+1+l = p.2.1) (m : ℕ) :
    (path p m)[l]? = some (shaft p m k) := by
  induction l generalizing p m with
  | zero =>
    rw [cons_path (by omega)]
    simp only [shaft,Nat.add_zero] at *
    rw [ite_eq_left h,ite_eq_left h]
    change some (m,p.1,(p.2.2 (p.2.1-1)).2.2.1) = _
    rw [show p.2.1-1=k by omega]
  | succ l ih =>
    rw [cons_path (by omega),List.getElem?_cons_succ,ih (by change _ = p.2.1-1; omega)]
    have c : k+1 ≠ p.2.1 := by omega
    rw [shaft,shaft,ite_eq_right c,ite_eq_right c]
    change some ((if k+1=p.2.1-1 then (p.2.2 (p.2.1-1)).2.1 else (p.2.2 (k+1)).2.1),
      (if k+1=p.2.1-1 then (p.2.2 (p.2.1-1)).1 else (p.2.2 (k+1)).1),
      (p.2.2 k).2.2.1) = _
    split <;> simp [*]

theorem shaft_label (h : k+1+l = Bands.Level.depth x i.val) :
    (shaft (x.2 i.val) (x.1.1.1.1.2.1 i.val) k).1 = Bands.Level.label x i.val l := by
  unfold Bands.Level.label shaft
  change (if k+1 = Bands.Level.depth x i.val then _ else _) = _
  by_cases u : l = 0
  · subst l;rw [ite_eq_left (by omega),ite_eq_left rfl]
  rw [ite_eq_right (by omega),ite_eq_right u,show Bands.Level.depth x i.val-l=k+1 by omega]

end Logbook
end NR15.Root.High
