import NR15.Expense.Limits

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


structure Stat (N Q L : ℕ) (M : Model R V A) (j n : ℕ) (cost : Widths) : Prop where
  scale : M.scale = L
  sizes : ∀ β, (side M.conf.2 β).1 ≤ spanAt N Q β
  bound : M.tickets ≤ N
  phase : j ≤ 10*L
  trials : n ≤ N
  energy : ∀ b, M.energy b ≤ spanAt N Q b
  widths : ∀ b, cost b ≤ 32*spanAt N Q b
  sq : L*L ≤ 16*Q

namespace Stat
variable (h : Stat N Q L M j n cost₀)
include h

theorem width (s : Frame N Q w L τ) : Source.load M.conf ≤ N := by
  have x : M.conf.2.1.1 ≤ spanAt N Q true := h.sizes true
  have y : M.conf.2.2.1 ≤ spanAt N Q false := h.sizes false
  exact max_le (x.trans (s.sides true).2) (y.trans (s.sides false).2)

theorem delay (s : Frame N Q w L τ) :
    maxDelay M.conf * M.scale ≤ 2*N := by
  change (Source.load M.conf/M.scale+1) * M.scale ≤ _
  rw [Nat.succ_mul,h.scale]
  have y := h.width s
  have x := Nat.div_mul_le_self (Source.load M.conf) L
  have z := s.len
  omega

theorem costBy (s : Frame N Q w L τ) (b : Bool) :
    delayFee M.conf b * M.scale ≤ 2*spanAt N Q b := by
  change ((side M.conf.2 b).1/M.scale+1) * M.scale ≤ _
  rw [Nat.succ_mul,h.scale]
  have x := (Nat.div_mul_le_self (side M.conf.2 b).1 L).trans (h.sizes b)
  have z := s.small.trans (s.sides b).1
  omega

theorem rate (s : Frame N Q w L τ) (b : Bool) :
    tariff M j (spanAt N Q) cost₀ b ≤ 200000*spanAt N Q b := by
  have v := h.costBy s b
  have x := h.energy b
  have y := h.widths b
  have z := s.small.trans (s.sides b).1
  have e₀ := h.sq
  have a := Nat.mul_le_mul_right L h.phase
  rw [Nat.mul_assoc] at a
  rw [tariff,bonusAt,h.scale,Nat.mul_add j,Nat.mul_one]
  rw [h.scale] at v
  have t := h.phase
  have u := (s.sides b).1
  omega

theorem scaled (s : Frame N Q w L τ) (T : Caps) :
    volume T (tariff M j (spanAt N Q) cost₀) ≤ 200000*volume T (spanAt N Q) := by
  rw [volume,volume,Nat.mul_add]
  have x (b : Bool) := Nat.mul_le_mul_left (T b).card (h.rate s b)
  simp only [← Nat.mul_assoc] at *
  specialize x false
  have y := Nat.mul_le_mul_left (T true).card (h.rate s true)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 200000] at y
  rw [Nat.mul_comm _ 200000] at x
  exact Nat.add_le_add x y

end Stat
end Expense
end Wire
end NR15.WP
