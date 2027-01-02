import NR15.Flag.VesselPaid
import NR15.Flag.WarmPrint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
    {y z : ℝ}


namespace Warm
/-- The numerical update of a retained black entry. -/
abbrev Feed (F : Type) := Task F × Note F
def heavy (δ : ℝ) : Row (Feed F) (Gift F) :=
  fun a u t => ∃ y, y ≤ t ∧ Price (demand a.1,a.2.1.2) δ y ∧
    black a.1 (dark (demand a.1,a.2.1.2)) = u

def copies (δ : ℝ) : Row (Feed F) (State F) :=
  fun a v t => ∃ u, heavy δ a u t ∧ size (a.1,u) t ∧ v = save (a.1,u)

theorem paid_heavy (h : 0 < δ) : Bill F (heavy (F:=F) δ) := by
  apply Bill.uniform
  intro I a b T r
  choose y e m z using r
  have t : Budget T := fun i => (m i).one.trans (e i)
  have g := Fixed.var.paid (F:=F) a t
  have p := (g.fst.thenFixed demandFixed t).pair g.snd.fst.snd
  have v := (paid_dark _ m h).mono e
  exact (g.fst.pair (p.seq v)).thenFixed fixed_black t |>.congr z

theorem paid_copies (h : 0 < δ) : Bill F (copies (F:=F) δ) := by
  apply Bill.uniform
  intro I a b T r
  choose u e k z using r
  have t : Budget T := fun i => (k i).1.1
  have g := (Fixed.var.paid (F:=F) a t).fst.pair ((paid_heavy h).paid e)
  exact (g.seq (paid_save k)).congr (fun i => (z i).symm)
end Warm

theorem retained_black (v : Task F) (a : Hearth.Seal F × Copper.Reply F)
    (lt : i < v.1.1) :
    note (black v a).2 i = note (book v).2 i := by
  simp [note,black,store,lt.ne,lt.ne']

theorem sheet_black (v : Task F) (a : Note F) :
    (note (black v (Warm.dark (demand v,a.1.2))).2 v.1.1).1.2.1.1 = a.1.2.1.1 := by
  rw [latest_black]
  rfl

end NR15.Flag.Aux.Vessel
