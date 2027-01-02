import NR15.Root.Turn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Turn
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Ledger Port
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {n m k l : ℕ}

def job (F : Type) [Field F] [DecidableEq F] (p : 0 < ε) : Job F (Request F) (Receipt F) :=
  ((Job.fast _ _ quick_picked).along _root_.id (by circuit)).seq <|
    ((Job.fast _ _ quick_sign).along pen (by circuit)).seq <|
    ((Job.fast _ _ quick_make).along _root_.id (by circuit)).seq <|
    ((Phase.revise F p).along Prod.snd (by circuit)).seq <|
    ((Job.fast _ _ quick_send).along site (by circuit)).seq <|
    ((Job.fast _ _ quick_answerAt).along (fun x => probe x.1) (by circuit)).seq
      (Job.step (fun x => (x.1.1.2,x.1.1.1.1.1.2,x.1.2,x.2)) (by circuit))

def wage (x : Request F) :=
  x.2.1.2.1+1 + handCost (pen (cut x))+1 + (total x.1.2.1+1) +
    (charge (site (formed x))+1) + (Ledger.time (probe (formed x))+1)

theorem run (p : 0 < ε) (x : Request F)
    (r : (Phase.revise F p).Runs (asked x).2 (formed x).2 k)
    (l : k+wage x ≤ n) : (job F p).Runs x (receipt x) n := by
  have a := (Phase.revise F p).pos r
  refine ⟨cut x,⟨rfl,rfl,?_⟩,draft x,⟨rfl,rfl,?_⟩,asked x,⟨rfl,rfl,?_⟩,
    formed x,⟨rfl,(Phase.revise F p).mono r ?_⟩,(formed x,send (site (formed x))),
    ⟨rfl,rfl,?_⟩,((formed x,send (site (formed x))),answerAt (probe (formed x))),
    ⟨rfl,rfl,?_⟩,rfl,?_⟩
  all_goals unfold wage at l
  · exact show x.2.1.2.1+1 ≤ n by omega
  · exact show handCost (pen (cut x))+1 ≤ n by omega
  · exact show total x.1.2.1+1 ≤ n by omega
  · omega
  · exact show Ledger.charge (site (formed x))+1 ≤ n by omega
  · exact show Ledger.time (probe (formed x))+1 ≤ n by omega
  omega

end NR15.Root.Board.Turn
