import NR15.Horizon.Capped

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

namespace Horizon.Frame
variable (g : Frame u b c D D' t a₁) (r₁ : j ≤ tests t + 1)
include g r₁

theorem supply : New.arrivals (part b c a₁ j) (extent b) =
    bandSites c (extent b) (cutAt b a₁ j) := by
  ext i
  rw [New.arrivals,bandSites,mem_filter,mem_filter,part,Crop.site (g.range r₁).2]
  exact ⟨fun ⟨⟨v,u⟩,l⟩ => ⟨v,l,u⟩,fun ⟨v,l,u⟩ => ⟨⟨v,u⟩,l⟩⟩

theorem actual_sum : extent (part b c a₁ j) + size (deck t a₁ j) ≤ tall u :=
  le_trans (Nat.add_le_add (g.range r₁).2 (g.target_le r₁)) g.total

theorem due_space :
    New.stock u (part b c a₁ j) (extent b) + tax u (deck t a₁ j) ≤ space u := by
  let y := part b c a₁ j
  let t₀ := deck t a₁ j
  let S := New.arrivals y (extent b)
  have d₀ : S.card ≤ extent y :=
    le_trans (card_le_card (show S ⊆ Finset.range (extent y) from
      fun _ h => mem_range.mpr (in_sites (mem_filter.mp h).1))) (card_range _).le
  have x : (dark S (ink y)).card ≤ extent y := le_trans (card_le_card (filter_subset ..)) d₀
  have f : (dark (Finset.range (size t₀)) (color t₀)).card ≤ size t₀ :=
    le_trans (card_le_card (filter_subset ..)) (card_range _).le
  change S.card * (4*short u) + (dark S (ink y)).card * tall u +
    ((Finset.range (size t₀)).card * short u +
    (dark (Finset.range (size t₀)) (color t₀)).card * tall u) ≤ 8*tall u*tall u
  rw [card_range]
  have h : extent y + size t₀ ≤ tall u := g.actual_sum r₁
  have m := g.accurate.fit.short
  have e := Nat.mul_le_mul d₀ (Nat.mul_le_mul_left 4 m)
  have l := Nat.mul_le_mul_left (size t₀) m
  nlinarith only [e,l,Nat.mul_le_mul_right (tall u) x,Nat.mul_le_mul_right (tall u) f,
    Nat.mul_le_mul_right (tall u) h,
    Nat.zero_le (size t₀*tall u),Nat.zero_le (tall u*tall u)]

theorem due :
    New.stock u (part b c a₁ j) (extent b) + tax u (deck t a₁ j) ≤ credit u a₁ j := by
  have f := g.supply r₁
  cases j with
  | zero =>
    have e : New.arrivals (part b c a₁ 0) (extent b) = ∅ := by
      rw [f];exact eq_empty_of_forall_notMem fun _ h => (mem_filter.mp h).2.2.not_ge (mem_filter.mp h).2.1
    simp [New.stock,worth,e,tax,WP.volume,dark,Gather.chargeAt,colored,deck,strip,tape,size,lengthAt,credit]
  | succ j =>
    rw [credit,ite_eq_right (Nat.succ_ne_zero j),Nat.succ_sub_one,charge]
    refine le_min ?_ (g.due_space r₁)
    let S := bandSites c (extent b) (limit a₁ j)
    have l := g.correct.amount j (by omega) false
    have e := g.correct.amount j (by omega) true
    rw [New.stock,worth,f]
    change S.card * (4*short u) + (dark S (ink c)).card * tall u +
      ((Finset.range (terms a₁ j)).card * short u +
        (dark (Finset.range (terms a₁ j)) (color t)).card * tall u) ≤
        usage a₁ j false * (4*short u) + usage a₁ j true * tall u
    change S.card + (Finset.range (terms a₁ j)).card ≤ usage a₁ j false at l
    change (dark S (ink c)).card + (dark (Finset.range (terms a₁ j)) (color t)).card ≤
      usage a₁ j true at e
    nlinarith only [Nat.mul_le_mul_right (4*short u) l,Nat.mul_le_mul_right (tall u) e,
      Nat.zero_le ((Finset.range (terms a₁ j)).card*short u)]
end Horizon.Frame

end NR15.Gate
