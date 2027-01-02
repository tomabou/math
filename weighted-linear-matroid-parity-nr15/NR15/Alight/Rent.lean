import NR15.Alight.Answer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight
variable {f₀ : Fees} {v' : Raw F X} {rate : ℕ} {g L₀ : Mem ℕ}
  {α₀ : Buckets.Table F} {η : ℝ}
variable {req : Req F X} {out : Output F X} {t₀ : ℕ}

def charge (F X : Type) [Field F] [DecidableEq F] (δ : ℝ) (d : ℕ) :
    Row (Req F X) (Output F X) :=
  fun r z T => z = bundle r ∧ ∀ β, Buckets.service (kernel F) δ d (send r β) (get z β) T

theorem bill_charge (X : Type) (a₁ : 0 < δ) (k : ℕ) : Bill F (charge F X δ k) := by
  apply Bill.uniform
  intro I a z T y
  have e (i : I) : (extent (board (leg (a i))):ℝ)+1 ≤ T i := by
    have p := ((y i).2 true).1
    rw [Nat.cast_add] at p
    exact le_trans (add_le_add_left (le_add_of_nonneg_left (by positivity)) _) p
  have b₀ : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (e i)
  have w₁ (β) := (Paid.mono (Paid.pull (quick_send (F:=F) β) a) e).seq
    ((Buckets.bill_service (kernel F) a₁ k).paid fun i => (y i).2 β)
  have u := (show Fixed F (@leg F X) by circuit).paid a b₀
  exact (u.pair ((w₁ true).pair (w₁ false))).congr fun i => by
    rw [(y i).1];rfl

def dims (f : Fees) (D : Factors F) : Batch.Dims :=
  (baseR f,piece f,block f,width D)

structure Quoted (f : Fees) (D : Factors F) (δ : ℝ) (k : ℕ) (τ : ℝ) : Prop where
  base : 1 ≤ τ
  heap : (heap f:ℝ) ≤ τ
  price : Buckets.price δ k (dims f D) τ
  enough : ∀ β, piece f ≤ size f β
  bound : ∀ β, size f β ≤ 4*baseN f

theorem Quoted.pos (y : Quoted f₀ D δ k τ) (β : Bool) : 0 < size f₀ β := by
  obtain ⟨_,_,_,_,g,_⟩ := y.price
  exact g.row.trans_le (y.enough β)

def mass (S : Finset ℕ) (b : Board) (f : Fees) :=
  S.card * (2*size f false) + (dark S (ink b)).card * (2*size f true)
def effort (f : Fees) (b : Board) (S : Finset ℕ) (M : ℕ) :=
  baseN f + M + 1 + mass S b f + 5*baseN f*block f
def budget (f : Fees) (b : Board) (S : Finset ℕ) (M : ℕ) (τ : ℝ) :=
  100 * (effort f b S M:ℝ) * τ


theorem budget_local (u : (heap f₀:ℝ) ≤ τ) (v : (n:ℝ) ≤ τ) (r : 1 ≤ τ) (m : ℕ) :
    Sponsor.amount (baseN f₀) (heap f₀) n 0 m ≤ budget f₀ b S m τ := by
  have x := zero_le_one.trans r
  rw [Sponsor.amount,budget,effort]
  push_cast
  have y : (heap f₀:ℝ) + n + 0 + 1 ≤ 3*τ := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left y (by positivity)) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ x
  linarith [Nat.cast_nonneg (α:=ℝ) (mass S b f₀),show (0:ℝ) ≤ 5*baseN f₀*block f₀ by positivity]

theorem budget_batch (r : 1 ≤ τ) (y : Buckets.cells (send req β) ≤
    2*effort f₀ b S m) (u : (send req β).2.2.1 ≤ baseN f₀) :
    ((send req β).2.2.1:ℝ)+1+2*(Buckets.cells (send req β):ℝ)*τ ≤ budget f₀ b S m τ := by
  have b₁ : baseN f₀ + 1 ≤ effort f₀ b S m := by unfold effort;omega
  have g : (↑((send req β).2.2.1):ℝ)+1 ≤ effort f₀ b S m := by
    exact_mod_cast (Nat.add_le_add_right u 1).trans b₁
  have z : (Buckets.cells (send req β):ℝ) ≤ 2*effort f₀ b S m := by exact_mod_cast y
  have t := zero_le_one.trans r
  unfold budget
  nlinarith only [z,g,r,t,mul_le_mul_of_nonneg_right z t,
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (effort f₀ b S m)) r,
    Nat.cast_nonneg (α:=ℝ) (effort f₀ b S m)]


end Alight
end NR15.Gate
