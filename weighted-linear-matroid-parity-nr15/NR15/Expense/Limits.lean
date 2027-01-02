import NR15.Expense.Pace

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


structure Tuned (N Q w L : ℕ) (τ ε : ℝ) (d : ℕ)
    (J : Zone D X) (sens : Sensor F X) (driver : Driver P) : Prop where
  height : (J.cfg.tall:ℝ) ≤ τ
  read : (sens.width J.cfg.board:ℝ) ≤ τ
  slow : L ≤ J.cfg.speed
  fast : (J.cfg.speed:ℝ) ≤ drift L τ
  rate : M.scale = L
  total : Padded N Q J.cfg.total
  tile : ∀ β, (side J.cfg.tile β).1 ≤ N
  terms : Size Q w τ ε d driver.1

namespace Tuned
variable (e₀ : Tuned N Q w L τ ε d J sens driver)
include e₀

theorem pace (h : Frame N Q w L τ) : (Back.pace sens J.cfg:ℝ) ≤ drift L τ := by
  rw [Back.pace,J.scale,e₀.rate,Nat.cast_max,max_le_iff]
  refine ⟨?_,e₀.fast⟩
  push_cast
  change (L:ℝ) * ((J.cfg.tall:ℝ) + (sens.width J.cfg.board:ℝ) + 1) ≤ _
  have z := mul_le_mul_of_nonneg_left e₀.height (show (0:ℝ) ≤ L by positivity)
  have y := mul_le_mul_of_nonneg_left e₀.read (show (0:ℝ) ≤ L by positivity)
  have t := mul_le_mul_of_nonneg_left h.one (show (0:ℝ) ≤ L by positivity)
  unfold drift
  linarith only [z,y,t,Nat.cast_nonneg (α:=ℝ) L]

theorem tiles : Back.maxRow J.cfg.tile ≤ N :=
  max_le (e₀.tile true) (e₀.tile false)

theorem forward (h : Frame N Q w L τ) :
    Front.maxWait J.cfg.2.1 * L ≤ 6*batch N w := by
  have z : Front.widest J.cfg.2.1 ≤ N := e₀.tiles
  have s : J.cfg.2.1.1.1.2 = L := J.scale.trans e₀.rate
  rw [Front.maxWait,s]
  apply (Nat.div_mul_le_self ..).trans
  rw [Front.maxWork]
  have a := h.batch_le
  have t := h.wide
  omega

theorem backward (h : Frame N Q w L τ) :
    Back.maxWait J.cfg * L ≤ 6*batch N w := by
  have z := e₀.tiles
  have a := h.batch_le
  have t := h.wide
  rw [Back.maxWait,J.scale,e₀.rate,max_mul_of_nonneg _ _ (Nat.zero_le L)]
  refine max_le ((Nat.div_mul_le_self ..).trans (by omega))
    ((Nat.mul_le_mul_left _ e₀.slow).trans ((Nat.div_mul_le_self ..).trans ?_))
  have v : Back.maxRow J.cfg.total ≤ N := max_le
    ((e₀.total true).le.trans (h.sides true).2)
    ((e₀.total false).le.trans (h.sides false).2)
  omega

theorem limits (h : Frame N Q w L τ) (slack : 0 < ε) :
    Limits (net sens core d slack u (batch N w) (price N w τ) (drift L τ))
      sens driver J d ε (allowance N w τ) :=
  ⟨⟨h.batch_pos,h.plan e₀.terms slack e₀.rate e₀.total,h.mark e₀.rate e₀.total,h.recv⟩,
    e₀.pace h,h.wait (e₀.forward h) e₀.height,h.wait (e₀.backward h) e₀.height⟩
end Tuned

end Expense
end Wire
end NR15.WP
