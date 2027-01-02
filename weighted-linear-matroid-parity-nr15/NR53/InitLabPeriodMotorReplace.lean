import NR53.InitLabPeriodMotorObserve
import NR53.InitLabPeriodMotorOutcome

/-! Installing a fresh array of marked costs after an endpoint is a fixed operation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T₀ : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable {w : ℕ} {Z : Selection p} {T : Selection d} {E R : Selection p}
  {sig : Stock.Ticket} {b₀ : NR53.Counts}
open Stock NR53.Interval
variable {W : Snapshot d p h} {q B : NR53.Counts} {τ : ℕ}

def State.replaceFees (s : State) (a : Mem ℤ) : State :=
  (request s.rows s.pairs a s.tree s.live,s.elapsed,s.moving)

theorem Header.replaceFees (y : Header s Y) (a : Mem ℤ) : Header (s.replaceFees a) Y :=
  ⟨y.rows,y.pairs,y.edges,y.live,y.dual⟩

theorem Waiting.replaceFees (y : Waiting s Y) (a : Mem ℤ) : Waiting (s.replaceFees a) Y :=
  ⟨y.toHeader.replaceFees a,y.retry,y.reset⟩

theorem Size.replaceFees (y : Size s u j) (a : Mem ℤ) : Size (s.replaceFees a) u j :=
  ⟨y.edge,y.rows,y.width,y.pairs⟩

theorem Size.reconsider (y : Size s u j) (a : Mem ℤ) : Size (s.reconsider a) u j := by
  refine ⟨?_,y.rows,y.width,y.pairs⟩
  change (s.current _).1 + 1 ≤ 2*s.rows
  rw [State.current_count]
  exact y.edge

/-! Uniform charged programs to reset the tree or replace the fees alone. -/
theorem paid_reconsider {r : I → State} {a : I → Mem ℤ}
    (y : FitsFee (fun i => (r i).1) Q T₀) :
    Paid F (fun i => (r i,a i)) (fun i => (r i).reconsider (a i)) T₀ := by
  have x := Paid.input (F:=F) (a:=fun i => (r i,a i)) (T:=T₀)
  have t := (x.fst.pair x.fst.snd.fst).seq (paid_current y)
  have g := x.fst.snd.snd.thenFixed
    ((Fixed.num 0).pair (Fixed.var (F:=F) (X:=Bool))) y.budget
  exact (x.fst.fst.fst.pair (x.snd.pair (t.pair x.fst.fst.snd.snd.snd))).pair g

/-! Entry-level observation has a single tree evaluation costing at most a constant times the row scale times the input width. -/
theorem Size.repricing {N : ℕ} (z : Size s u N) :
    degree s * degree s ≤ 9*(u^12*N) := by
  have p := z.rows
  have q := z.width
  have h := z.edge
  calc
    _ ≤ (3*u^12)*(3*N) := Nat.mul_le_mul (by unfold degree; omega) (by unfold degree; omega)
    _ = _ := by ring

theorem paid_reprice {r : I → State} {a : I → Mem ℤ} {U N : I → ℕ}
    (v : ∀ i, Size (r i) (U i) (N i)) :
    Paid F (fun i => (r i,a i)) (fun i => (r i).reconsider (a i))
      (fun i => (↑(9*((U i)^12*N i):ℕ):ℝ)) := by
  apply paid_reconsider (Q:=fun i => degree (r i))
  refine ⟨⟨fun i => Nat.succ_pos _,?_⟩,?_,?_,?_⟩
  · intro i
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (v i).repricing
  · intro i
    change (r i).rows < 2*(r i).rows+1
    omega
  · exact fun i => Nat.lt_succ_of_le (v i).edge
  intro i
  apply Nat.cast_le.mpr
  have l := (v i).edge
  have m := (v i).rows
  have b := (v i).pairs
  have d := Nat.mul_le_mul_right (N i) (show 1 ≤ U i ^ 12 by omega)
  change (r i).pairs ≤ _
  omega

end Motor
end Bound

end NR53.Branched.Rescan.Period
