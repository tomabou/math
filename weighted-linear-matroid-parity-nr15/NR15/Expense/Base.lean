import NR15.Expense.Statistics

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}
variable {steps : ℕ → Level M} {cost : ℕ → Widths}

namespace Expense
open Root.Bands (count)
variable {N L M₀ Q w r₀' k₀ t₀ : ℕ} {τ : ℝ}


def base (N w L : ℕ) := batch N w * L * L
def mass (N Q w L : ℕ) (T : Caps) := base N w L + volume T (spanAt N Q)
def bound (N Q w L : ℕ) (τ : ℝ) (T : Caps) :=
  100000000000*mass N Q w L T*τ

namespace Frame
variable (s : Frame N Q w L τ)
include s

theorem low : N ≤ base N w L :=
  (s.batch_le.trans (Nat.le_mul_of_pos_right _ s.scale)).trans (Nat.le_mul_of_pos_right _ s.scale)

theorem flat_bound (h : Stat N Q L M j n cost₀) :
    flat M j n ≤ 4096*base N w L := by
  have v := h.delay s
  have a : j*(128*fixedCost M) ≤ 1280*base N w L := by
    rw [fixedCost,h.scale]
    apply (Nat.mul_le_mul h.phase (Nat.mul_le_mul_left 128
      (Nat.mul_le_mul_right L (h.bound.trans s.batch_le)))).trans
    unfold base; exact le_of_eq (by ring)
  have b : n*(32*M.scale) ≤ 32*base N w L := by
    rw [h.scale]
    apply (Nat.mul_le_mul_right (32*L) (h.trials.trans s.batch_le)).trans
    rw [base,← Nat.mul_assoc 32]
    have z := Nat.le_mul_of_pos_right (32*(batch N w*L)) s.scale
    exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))
  have y := Nat.mul_le_mul_right L s.batch_le
  have u₀ := Nat.le_mul_of_pos_right (batch N w*L) s.scale
  have z : (2*n+1)*M.scale ≤ 3*base N w L := by
    rw [h.scale,Nat.succ_mul,Nat.mul_assoc]
    have t := Nat.mul_le_mul_right L h.trials
    have m := Nat.le_mul_of_pos_left L s.wide
    unfold base
    omega
  have x := s.low
  unfold flat
  omega

theorem quote_bound (h : Stat N Q L M j n cost₀) (T : Caps) :
    quote M j n (spanAt N Q) cost₀ T ≤ 200000*mass N Q w L T := by
  rw [quote,mass,Nat.mul_add]
  exact Nat.add_le_add ((s.flat_bound h).trans (Nat.mul_le_mul_right _ (by decide))) (h.scaled s T)

theorem traffic (h : Stat N Q L M j n cost₀) (T : Caps) :
    rounds (quote M j n (spanAt N Q) cost₀ T) (batch N w) M.scale * batch N w * L ≤
      200002*mass N Q w L T := by
  let p := quote M j n (spanAt N Q) cost₀ T
  let a := batch N w
  have b := (Nat.mul_le_mul_right L (Nat.div_mul_le_self (p/L) a)).trans (Nat.div_mul_le_self p L)
  have c : a*L ≤ mass N Q w L T :=
    (Nat.le_mul_of_pos_right _ s.scale).trans (Nat.le_add_right ..)
  have e : p ≤ 200000*mass N Q w L T := s.quote_bound h T
  change rounds p a M.scale*a*L ≤ _
  rw [rounds,h.scale,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega
end Frame
end Expense
end Wire
end NR15.WP
