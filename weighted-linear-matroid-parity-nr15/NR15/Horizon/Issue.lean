import NR15.Horizon.Desk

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
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
def issue (sens : Sensor F X) (k : ℕ) (slack : 0 < δ) :
    Row (Job F X) (Report F × Tags) :=
  fun z y T => (billAt z:ℝ)+1 ≤ T ∧ ∃ a r v w,
    New.supply δ k (leg z) a v ∧ v ≤ T ∧ Gather.search (combine sens) k slack (meet (z,a)) r w ∧
    w ≤ T ∧ write z a r = y.1 ∧ mark z r = y.2

theorem paid_issue (sens : Sensor F X) (k : ℕ) (slack : 0 < δ) :
    Bill F (issue sens k slack) := by
  apply Bill.uniform
  intro I a y T z
  choose m r v w u₁ e x l f₁ f₂ using fun i => (z i).2
  have b₁ : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (z i).1
  have v₁ := (fixed_leg.paid a b₁).seq (((New.bill_supply slack k).paid u₁).mono e)
  have y₁ := (Paid.input.pair v₁).seq (Paid.mono (Paid.pull quick_meet
    (fun i => (a i,m i))) (fun i => le_trans
      (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right ..)) _) (z i).1))
  have g := y₁.seq (((Gather.bill (combine sens) k slack).paid x).mono l)
  have p₀ := Paid.input.pair (v₁.pair g)
  have h₁ := p₀.thenFixed (show Fixed F
    (fun z : Job F X × New.Refill F × Response => write z.1 z.2.1 z.2.2) by circuit) b₁
  have h₂ := (p₀.thenFixed (show Fixed F (fun z : Job F X × New.Refill F × Response =>
    (z.1.1.1.1,z.1.1.1.2.1,z.2.2.2)) by circuit) b₁).seq
      (Paid.mono (Paid.pull quick_restore (fun i => ((a i).1.1.1,(a i).1.1.2.1,(r i).2)))
        fun i => le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left ..)) _) (z i).1)
  exact (h₁.congr f₁).pair ((h₂.pair p₀.fst.snd.fst.snd).congr f₂)

def invoice (u : Spec) (b c : Board) (D : Factors F) (t : Tape)
    (T : Caps) (τ : ℝ) :=
  ((20*baseline u + 2*New.stock u c (extent b) + 2*tax u t + WP.volume T (span u):ℕ):ℝ)*
    cash u τ + shift u D

theorem invoice_le (r : Rates u D δ k τ) (y : New.Accurate u c D) (b : Board)
    (t : Tape) (T : Caps) :
    (20:ℝ)*baseline u ≤ invoice u b c D t T τ ∧
    New.toll u c D (extent b) τ ≤ invoice u b c D t T τ ∧
    Gather.cost u D T t τ ≤ invoice u b c D t T τ := by
  have h := cash_nonneg u r.frame.one
  have e : 0 ≤ shift u D := by unfold shift;positivity
  have g : (20:ℝ)*baseline u ≤ (↑(20*baseline u):ℝ)*cash u τ := by
    rw [Nat.cast_mul,Nat.cast_ofNat];exact le_mul_of_one_le_right (by positivity) (cash_one u r.frame.one)
  exact ⟨g.trans (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) h)
    (le_add_of_nonneg_right e)),(fresh_le y r _).trans (le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) h) (le_add_of_nonneg_right e)),
    (search_le r t T).trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) h) _)⟩
end Horizon

end NR15.Gate
