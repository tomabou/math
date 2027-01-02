import NR15.Expense.Plan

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


def Padded (N Q : ℕ) (rows : Rows) :=
  ∀ β, (side rows β).1 = spanAt N Q β

def Size (Q w : ℕ) (τ ε : ℝ) (d : ℕ) (dim : Batch.Dims) :=
  Batch.rowTile dim = Q ∧ Batch.colTile dim = w ∧
  ∃ x y z, Batch.Tile ε d dim x y z (product Q w τ)

namespace Frame
variable (h : Frame N Q w L τ)
include h

theorem boost : (batch N w:ℝ) ≤ batch N w*τ :=
  le_mul_of_one_le_right (by positivity) h.one

theorem drift_wait (a : i*L ≤ k*batch N w) :
    (i:ℝ)*drift L τ ≤ k*(128*(batch N w)*τ) := by
  have z : 0 ≤ τ := zero_le_one.trans h.one
  have m : (i:ℝ)*L ≤ k*(batch N w) := by exact_mod_cast a
  unfold drift; linarith only [mul_le_mul_of_nonneg_right m (show 0 ≤ τ from z)]

theorem wait (a : i*L ≤ 6*batch N w) (s : (k:ℝ) ≤ τ) :
    (i:ℝ)*drift L τ + batch N w*((k:ℝ)+1)+batch N w ≤ price N w τ := by
  have z := h.drift_wait a
  have w₀ := mul_le_mul_of_nonneg_left s (show 0 ≤ (batch N w:ℝ) by positivity)
  norm_num at z
  unfold price
  linarith only [z,w₀,h.boost,show (0:ℝ) ≤ batch N w by positivity]

theorem source (a : k ≤ N) (s : (i:ℝ) ≤ τ) :
    ((k/L+1:ℕ):ℝ)*drift L τ + batch N w*((i:ℝ)+1)+batch N w ≤ price N w τ := by
  apply h.wait _ s
  rw [Nat.succ_mul]
  have z := h.batch_le
  have e₀ := h.len
  have w := Nat.div_mul_le_self k L
  omega

theorem plan {dim : Batch.Dims} (z : Size Q w τ ε d dim) (a : 0 < ε)
    (g : M.scale = L) (u₀ : Padded N Q J.cfg.total) (clk : Mode) :
    Plan ε d (batch N w) dim (params J clk) (allowance N w τ) (drift L τ) := by
  obtain ⟨x,y,i,j,k,v⟩ := z
  have p : 0 ≤ τ := zero_le_one.trans h.one
  refine ⟨a,?_,by unfold drift;positivity,i,j,k,_,v,?_⟩
  · unfold allowance
    linarith only [h.boost,show (0:ℝ) ≤ batch N w by positivity]
  intro b m
  simp only [Batch.delay,Batch.width,params,g,u₀ b]
  exact h.bill x y b m

theorem mark (g : M.scale = L) (a : Padded N Q J.cfg.total) (clk : Mode) :
    (waitMax (params J clk):ℝ)*drift L τ + batch N w + allowance N w τ ≤ price N w τ := by
  have v (b : Bool) : Batch.delay (params J clk) b * L ≤ 2*batch N w := by
    simp only [Batch.delay,Batch.width,params,g,a b,Nat.succ_mul]
    have x := (h.sides b).2
    have y := Nat.div_mul_le_self (spanAt N Q b) L
    have z := h.batch_le
    have f := h.len
    omega
  have t : waitMax (params J clk) * L ≤ 2*batch N w := by
    rw [waitMax,max_mul_of_nonneg _ _ (Nat.zero_le L)];exact max_le (v true) (v false)
  have r := h.drift_wait t
  norm_num at r
  unfold allowance price
  linarith only [r,h.boost,show (0:ℝ) ≤ batch N w by positivity]
end Frame

end Expense
end Wire
end NR15.WP
