import NR15.Flag.MenuBill
import NR15.Flag.MixTwice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


abbrev Single (F : Type) := Issue F × (Mix.Shelf × Mix.Shelf) × Grid F
abbrev DualPass (F : Type) :=
  Issue F × ((Mix.Shelf × Mix.Shelf) × Mix.Shelf × Mix.Shelf) × Grid F

def trial (x : Single F) : Mix.Trial F := (((deck x.1,x.2.1.1),x.2.1.2),x.2.2)
def ticket (x : DualPass F) : Mix.Ticket F := (((deck x.1,x.2.1.1),x.2.1.2),x.2.2)
def once (x : Single F) := Mix.move (trial x)
def twice (x : DualPass F) := Mix.twice (ticket x)

def oneCost (δ : ℝ) (x : Single F) (t : ℝ) :=
  Mix.priced δ (trial x) t ∧ ∀ c, (effort (script x.1 c):ℝ) ≤ t
def twoCost (δ : ℝ) (x : DualPass F) (t : ℝ) :=
  Mix.publicCost δ (ticket x) t ∧ ∀ c, (effort (script x.1 c):ℝ) ≤ t

theorem paid_once {q : ι → Single F} (g : 0 < δ)
    (y : ∀ i, oneCost δ (q i) (T i)) :
    Paid F q (once ∘ q) T := by
  have h : Budget T := fun i => (y i).1.budget
  have u := (Fixed.var (F:=F)).paid q h
  have a := u.fst.seq (paid_deck (q:=Prod.fst ∘ q) h (fun i => (y i).2))
  exact (((a.pair u.snd.fst.fst).pair u.snd.fst.snd).pair u.snd.snd).seq
    (Mix.move_paid (z:=trial ∘ q) g (fun i => (y i).1))

theorem paid_twice {q : ι → DualPass F} (g : 0 < δ)
    (y : ∀ i, twoCost δ (q i) (T i)) :
    Paid F q (twice ∘ q) T := by
  have h : Budget T := fun i => (y i).1.1.budget
  have u := (Fixed.var (F:=F)).paid q h
  have a := u.fst.seq (paid_deck (q:=Prod.fst ∘ q) h (fun i => (y i).2))
  exact (((a.pair u.snd.fst.fst).pair u.snd.fst.snd).pair u.snd.snd).seq
    (Mix.twice_paid (τ:=ticket ∘ q) g (fun i => (y i).1))

end NR15.Flag.Aux.Station.Menu

