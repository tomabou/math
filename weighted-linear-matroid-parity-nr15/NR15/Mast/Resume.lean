import NR15.Mast.Carried
import NR15.Flag.Turn
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
variable {κ : Replace.Packet F} {xs ys : List (Slip F (Fin n))}

set_option maxHeartbeats 2200000 in
theorem resume_wide (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    Wide (resume (sheet r p z v l u x)).1.1 := by
  have j := slots_fit a₀ g c e
  have k := sheet_wide a₀ c e
  have y := Window.access_sheet (sheet r p z v l u x) r p u (0,0,false) j
  exact Bound.Broad.of_file (x:=(slotInput (sheet r p z v l u x)).1.1.1.1)
    rfl rfl y.towers j.nested k

open NR53.Substitute.Pool NR15.Digit NR15.Flag.Renew

def Clean (s : Digit.Frame F) := Wide s.1.2.2.1.1

variable {t : Stage F} {s₀ : Digit.Frame F}

theorem clean (a : Allowed t s₀ u) : Clean (turn t s₀ u) :=
  resume_wide a.initial.full a.initial.ordered (masks t u) a.changes

theorem original (a : Allowed t s₀ u) (b : Clean s₀) :
    Contact.Still s₀.1.2.2.1.1 s₀.1.2.2.1.2.1 :=
  still a.initial.full a.initial.ordered b

theorem ports (a : Allowed t s₀ u) (b : Clean s₀) :
    ∃ a : Layout t.pairs (t.read s₀).live (Digit.width s₀), ∃ B e,
      Names a s₀.1.2.2.1.2.2 ∧
      Contact.Port (page t s₀ u) a (t.read s₀).chosen (chosen t.pairs u.1) (chosen t.rows u.2) B e :=
  Contact.ports a.initial.full (original a b) (masks t u) a.changes


end NR15.Mast
