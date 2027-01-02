import NR15.Flag.Cassette
import NR15.Flag.CassetteIssue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Cassette
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical NR15.Flag.Ordered NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {X Y : Type}

open Station.Menu
variable {j₀ : ℕ} {u : Record F} {e : Hearth.Seal F}
  {tag : History F}
abbrev Request (F : Type) := ((ℕ × ℕ × Mem ℕ × Ids) × Record F) × Hearth.Seal F × History F
def add (w : Request F) : Record F :=
  let out := w.2.1.1.1
  let old := w.1.2.1
  let loc := w.1.1
  ((Ramp.append old.1 loc.1 out.1 out.2.1,
    Foam.seats loc.2.2.1 loc.2.1 loc.2.2.2,
    Mix.extendShelf (old.2.2,out.2.2)),w.2.2)
def small (w : Request F) (d : ℝ) :=
  1 ≤ d ∧ (w.1.1.2.2.2.1:ℝ) ≤ d ∧
    ((Bundle.count w.2.1.1.1.2.2 + 1:ℕ):ℝ) ≤ d ∧
    ∀ c, ((Mix.get w.1.2.1.2.2 c).1:ℝ) ≤ d

theorem paid {w : ι → Request F} (y : ∀ i, small (w i) (T i)) :
    Paid F w (add ∘ w) T := by
  have h : Budget T := fun i => (y i).1
  have a : Fixed F (fun w : Request F => (add w).1.1) := by
    change Fixed F (fun w : Request F => Ramp.append w.1.2.1.1 w.1.1.1
      w.2.1.1.1.1 w.2.1.1.1.2.1)
    circuit
  have b := (Fixed.var (F:=F)).paid w h
  have d := Foam.paid_seats (u:=w) (F:=F) (a:=fun v => v.1.1.2.2.2)
    (r:=fun v => v.1.1.2.1) (ξ:=fun v => v.1.1.2.2.1)
    h (fun i => (y i).2.1) (by circuit) (by circuit) (by circuit)
  have c := (b.fst.snd.fst.snd.snd.pair b.snd.fst.fst.fst.snd.snd).seq
    (Mix.paid_extendShelf h (fun i => (y i).2.2.1) (fun i => (y i).2.2.2))
  exact ((a.paid w h).pair (d.pair c)).pair b.snd.snd

def stampBlack (n : ℕ) (v : History F) (w : Hearth.Demand F) (out : Copper.Reply F) :
    History F := (store v.1 n (w,out),v.2)
def stampWhite (n : ℕ) (v : History F) (w : Hearth.Bid F) :
    History F := (v.1,store v.2 n w)

end NR15.Flag.Aux.Cassette
