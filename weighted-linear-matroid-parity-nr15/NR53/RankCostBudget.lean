import NR53.RankEditCost
import NR53.RankFileInit

/-! A predetermined logarithmic height is sufficient for all the permanent labels of a whole movement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
open PriorityTree

def level (n : ℕ) := 2*(Bisect.depth n + 10)

theorem capacity_enough (n : ℕ) : 925*(n+1) ≤ limit (level n) := by
  have a : n+2 < 2^Bisect.depth n := Nat.lt_pow_succ_log_self (by decide) _
  refine le_trans ?_ (limit_two (Bisect.depth n + 10))
  rw [pow_add]
  norm_num
  omega

theorem paid_level (F : Type) [Field F] [DecidableEq F] :
    Paid F id level (fun n => (logFactor n:ℝ)) := by
  let x := Fixed.var (F:=F) (X:=ℕ)
  have h : Budget (fun n => (logFactor n:ℝ)) := by
    intro n
    change (1:ℝ) ≤ logFactor n
    exact_mod_cast (show 1 ≤ logFactor n from logFactor_pos n)
  exact (paid_depth x id h (fun _ => le_rfl)).thenFixed
    ((Fixed.num 2).times (x.inc (.num 10))) h

/-! Pay for sentinel creation and combine with a single pass over the edit array. -/
def initialReq (H : ℕ) : Request := ((H,start),0,0,noneOn)
theorem paid_init (F : Type) [Field F] [DecidableEq F] :
    Paid F id init (fun H => (initFee H:ℝ)) := by
  have h : Budget (fun H => (initFee H:ℝ)) :=
    volume_budget id (fun H => plan start.1.1 H 0)
  have x := Fixed.var (F:=F) (X:=ℕ)
  have z := Fixed.num 0 (F:=F) (X:=ℕ)
  have b := Fixed.bit false (F:=F) (X:=ℕ)
  have q : Fixed F initialReq :=
    (x.pair fixed_start).pair (z.pair (z.pair (b.pair (b.pair b))))
  have f := (q.paid id h).seq ((insert_program F).pull initialReq)
  exact (f.pair ((Fixed.num 1).paid id h)).pair ((z.empty.pair z.empty).paid id h)

abbrev Tape := ℕ × List Edit
def startArg (s : Tape) := (s.1,s.2.length,atEdit s.2)
def startBill (s : Tape) := initFee s.1+spent s.1 (init s.1) s.2+1
def startEnd (s : Tape) := state s.1 (init s.1) s.2

theorem tape_program (F : Type) [Field F] [DecidableEq F] :
    Paid F startArg startEnd (fun s => (startBill s:ℝ)) := by
  let req := fun s : Tape => ((s.1,init s.1),s.2)
  have x := Paid.input (a:=startArg) (F:=F) (T:=fun s => (startBill s:ℝ))
  have y : Paid F startArg (fun s => init s.1) (fun s => (startBill s:ℝ)) :=
    x.fst.seq (((paid_init F).pull (fun s : Tape => s.1)).mono
      (fun _ => Nat.cast_le.mpr (by unfold startBill;omega)))
  exact ((x.fst.pair y).pair x.snd).seq (((script_program F).pull req).mono
    (fun _ => Nat.cast_le.mpr (by simp only [total,req,startBill];omega)))

end NR53.OrderTree.Log
