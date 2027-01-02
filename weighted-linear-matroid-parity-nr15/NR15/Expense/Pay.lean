import NR15.Expense.Base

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


namespace Frame
variable (s : Frame N Q w L τ)
include s

theorem totalBound (v : n ≤ 82*L) (a : rounds k (batch N w) L*batch N w*L ≤
    200002*mass N Q w L T) :
    total n k (batch N w) L (price N w τ) (drift L τ) ≤ bound N Q w L τ T := by
  let m := rounds k (batch N w) L
  let c := mass N Q w L T
  let p := batch N w
  have b : (0:ℝ) ≤ τ := zero_le_one.trans s.one
  have x : (n:ℝ) ≤ 82*L := by exact_mod_cast v
  have x₀ : (m:ℝ)*p*L ≤ 200002*c := by exact_mod_cast a
  have x₁ : (p:ℝ)*L*L ≤ c := by
    exact_mod_cast (show p*L*L ≤ c from Nat.le_add_right ..)
  have x₂ : (L:ℝ) ≤ c := by
    exact_mod_cast ((s.len.trans s.low).trans (show base N w L ≤ c from Nat.le_add_right ..))
  have x₃ : (1:ℝ) ≤ L := by exact_mod_cast s.scale
  have x₄ := mul_le_mul_of_nonneg_right x (show (0:ℝ) ≤ m*p*τ by positivity)
  have x₅ := mul_le_mul_of_nonneg_right x (show (0:ℝ) ≤ p*L*τ by positivity)
  have x₆ := mul_le_mul_of_nonneg_right x₀ b
  have x₇ := mul_le_mul_of_nonneg_right x₁ b
  have x₈ := le_mul_of_one_le_right (show (0:ℝ) ≤ c by positivity) s.one
  unfold total finalFee Run.Flow.reserve price drift bound
  change 1+(n:ℝ)+((m:ℝ)*(n*(1024*p*τ)+2*p*(128*L*τ))+
    n*(2*p*(128*L*τ))+1) ≤ 100000000000*c*τ
  linarith only [x,x₂,x₃,x₄,x₅,x₆,x₇,x₈]

theorem circuit_fee (h : Stat N Q L M (layers u) xs.length (cost (layers u))) :
    total (length u) (endQuote M u xs (spanAt N Q) cost T) (batch N w) M.scale
      (price N w τ) (drift L τ) ≤ bound N Q w L τ T := by
  have z := s.traffic h T
  rw [h.scale] at z ⊢
  apply s.totalBound _ z
  have b := s.scale
  have a := h.phase
  unfold length
  omega

theorem depth_bound (h : Stat N Q L M (layers u) xs.length (cost (layers u)))
    (c : RunResult M G C xs q r H T opt u (spanAt N Q) cost) :
    depth r ≤ 200000*mass N Q w L T := by
  exact ((Nat.le_mul_of_pos_right _ M.valid).trans c.depth_le).trans (s.quote_bound h T)

end Frame
end Expense
end Wire
end NR15.WP
