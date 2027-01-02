import NR15.Contact.Space
import NR53.UncutResetDirect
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


variable {y : Branched.Sheet F} {H G : ℕ}
set_option maxHeartbeats 14000
def lift (z : Restart.Labels) (s : Mem Bool) :=
  let a := z.ids s
  ((a.1,z.signal F s,a.2.1),a.2.2)

theorem rebuild (y : Branched.Sheet F) :
    handles y = lift (F:=F) (header y) (afterBits (feed y)) :=
  congrArg (lift (F:=F) (header y)) (after_bits y)

theorem handles_match {y z : Branched.Sheet F} (h : header z = header y)
    (g : feed z = feed y) : handles z = handles y :=
  (rebuild z).trans ((congrArg₂ (lift (F:=F)) h
    (congrArg afterBits g)).trans (rebuild y).symm)

def leanLabel (y : Branched.Sheet F) : Restart.Labels :=
  let k := y.2.1
  ((y.1.1.1.1.1.1,k.1.1,k.1.2.1),k.2.1,y.1.1.1.1.2.1,k.2.2.2.2)

theorem leanHeader (y : Branched.Sheet F) : header y = leanLabel y := rfl

theorem slimLabel (y : Branched.Sheet F) : leanLabel (limited y) = leanLabel y := rfl

theorem slimFeed (y : Branched.Sheet F) : feed (limited y) = feed y := rfl

theorem slimHeader (y : Branched.Sheet F) : header (limited y) = header y :=
  (leanHeader _).trans ((slimLabel y).trans (leanHeader _).symm)

theorem limited_handles (y : Branched.Sheet F) :
    handles (limited y) = handles y :=
  handles_match (y:=y) (z:=limited y) (slimHeader y) (slimFeed y)

theorem limited_out (y : Branched.Sheet F) (π : Aux.Table F) :
    out (limited y) π = out y π := by
  exact congrArg (fun x => move (feed y,π) x.1) (limited_handles y)

theorem Limits.compact (h : Limits y π H G) : Limits (limited y) π H G := by
  have u := limited_handles y
  refine ⟨h.room,?_,?_,?_,h.width,h.aux,?_,?_⟩
  · rw [slimHeader];exact h.cols
  · rw [slimHeader];exact h.pairs
  · rw [slimHeader];exact h.axes
  · exact le_trans (le_of_eq (congrArg (fun z => z.1.1.2) u)) h.rows
  · exact le_trans (le_of_eq (congrArg (fun z => z.1.1.1) u)) h.labels


end NR15.Contact
