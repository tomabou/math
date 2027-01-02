import NR15.Flag.HearthSend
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

open Hearth
variable {J : Relay.Solver F} {d : ℝ}
    {a : Demand F} {w : Copper.Yield F} {x : Seal F}

/-- Both the replay tape and the original basis calculation are
available to a later retained epoch. -/
def issued (J : Relay.Solver F) (δ : ℝ) :
    Row (Demand F) (Seal F × Copper.Reply F) :=
  fun a u d => submitted J δ a u.1 d ∧
    ∃ w t, Copper.Built J (order a.1.1) w t ∧ t ≤ d ∧ w.1 = u.2

theorem paid_issue (J : Relay.Solver F) (h : 0 < δ) :
    Bill F (issued J δ) := by
  apply Bill.uniform
  intro I a b U r
  choose w t e p f using fun i => (r i).2
  have a₀ (i : I) := (r i).1
  have f₀ : Paid F a (fun i => (b i).1) U := (Hearth.compute J h).paid a₀
  have u : Paid F (fun i => (a i).1.1) w t :=
    (Hearth.paid_order (a:=fun i => (a i).1.1) J e).seq ((Copper.total J).paid e)
  exact f₀.pair ((Paid.input.fst.fst.seq (u.mono p)).fst.congr f)

theorem advance (j : submitted J δ a x d)
    (z : Copper.Built J (order a.1.1) w (t:ℝ)) (v : (t:ℝ) ≤ d) :
    issued J δ a (x,w.1) d :=
  ⟨j,w,_,z,v,rfl⟩

end NR15.Flag.Aux.Cassette
