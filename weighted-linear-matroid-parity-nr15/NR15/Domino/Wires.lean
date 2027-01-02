import NR15.Domino.Ports

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact


open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}


theorem namesUnique {b : Layout p S n} (g : Names a v) (h : Names b v) : a = b := by
  have u : a.leg = b.leg := by
    funext ⟨i,s⟩
    apply Fin.ext
    cases s
    · exact (g.tip i).symm.trans (h.tip i)
    exact (g.other i).symm.trans (h.other i)
  have t : a.unit = b.unit := funext fun j => Fin.ext ((g.one j).symm.trans (h.one j))
  cases a
  cases b
  congr

structure Wires (y : Branched.Sheet F) (a : Layout p S n) (b : Layout p T m)
    (V : Selection p) (e : Fin m ↪ Fin n) : Prop where
  back : ∀ j, pos (sent y) (e j).val = j.val
  label : ∀ j, address (sent y) j.val = (e j).val
  leg : ∀ i, e (b.leg i) = a.leg i
  unit : ∀ i : ↥T, ∃ j : ↥S, j.val = i.val ∧ e (b.unit i) = a.unit j
  color : ∀ i, e i ∉ a.domain V T →
    ((e i).val < y.1.1.1.1.1.2 ↔ i.val < (resume y).1.1.1.1.1.1.2)
  table : ∀ Z π, Aux.Stored (readable n y.2.2) y.1.1.1.1.1.2 Z π →
    Aux.Supported π Z (Set.range a.leg \ a.domain V T) →
    Aux.Updated (readable m (resume y).1.2.1) (resume y).1.1.1.1.1.1.2
      (restrict F e) Z π (out y π)


end NR15.Contact
