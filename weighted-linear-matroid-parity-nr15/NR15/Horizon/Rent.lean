import NR15.Horizon.Cash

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

def rent (u : Spec) (b : Board) (w : Mem ℕ) := 2*WP.volume (units b w) (span u)
def value (u : Spec) (b : Board) (D : Factors F) (w : Mem ℕ) :=
  rent u b w + bank (short u) b D

theorem past (h : Archive b D a) (g : RawAdds b D c D') (y : New.Accurate u c D')
    (z : Complete c D' q₀) (q : 0 < short u) :
    let m := keep c q₀.1
    value u m D' (expand b m a.1) ≤ value u b D a.1 + 3*New.stock u c (extent b) := by
  intro m
  have e := g.trim h.live z.live
  have f : Gate.fresh b m ⊆ New.arrivals c (extent b) := by
    rw [← New.arrivals_eq e]
    intro i r
    obtain ⟨s,w₁⟩ := mem_filter.mp r
    rw [y.firm.remaining z.live] at s
    exact mem_filter.mpr ⟨(mem_filter.mp s).1,w₁⟩
  have f₁ : dark (Gate.fresh b m) (ink m) ⊆ dark (New.arrivals c (extent b)) (ink c) :=
    fun _ v => mem_dark.mpr ⟨f (mem_dark.mp v).1,(mem_dark.mp v).2⟩
  have b₁ : bank (short u) m D' ≤ bank (short u) b D + New.stock u c (extent b) :=
    (e.increases h.live (y.fit.trim z.live) q).trans (Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card f)) (Nat.mul_le_mul_right _
        (card_le_card f₁))) _)
  have c₁ (β) : (units m (expand b m a.1) β).card ≤
      (units b a.1 β).card + (New.places c (extent b) β).card := by
    refine le_trans (card_le_card (e.arrivals h.saved β))
      (le_trans (card_union_le ..) (Nat.add_le_add_left (card_le_card ?_) _))
    intro i v
    obtain ⟨l,p₁⟩ := mem_colored.mp v
    exact mem_colored.mpr ⟨f l,p₁⟩
  have c₂ : WP.volume (units m (expand b m a.1)) (span u) ≤
      WP.volume (units b a.1) (span u) + WP.volume (New.places c (extent b)) (span u) := by
    have w₁ := Nat.add_le_add (Nat.mul_le_mul_right (span u false) (c₁ false))
      (Nat.mul_le_mul_right (span u true) (c₁ true))
    rw [add_mul,add_mul,add_add_add_comm] at w₁
    exact w₁
  have w₁ := c₂.trans (Nat.add_le_add_left (New.amount_le c (extent b) u) _)
  unfold value rent;omega

theorem rebate (v : Potential b w t c w' P T) (l : short u ≤ tall u) :
    WP.volume T (span u) + rent u c w' ≤ rent u b w + 2*tax u t +
    4*(P ∩ cols b).card*tall u := by
  have h₁ := Nat.mul_le_mul_right (short u) (v false)
  have h₂ := Nat.mul_le_mul_right (tall u) (v true)
  have h₃ := Nat.mul_le_mul_left (P ∩ cols b).card l
  simp only [rent,tax,WP.volume,span,spanAt,Bool.false_eq_true,↓reduceIte]
  linarith only [h₁,h₂,h₃]
end Horizon

end NR15.Gate
