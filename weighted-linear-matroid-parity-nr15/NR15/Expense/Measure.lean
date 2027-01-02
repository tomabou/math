import NR15.Expense.Fetch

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


variable {full : Sensor F Y} {x : Y} {mask : Mem Bool}

namespace Frame
variable (s : Frame N Q w L τ)
include s

theorem unitCost (T : Caps) (k : ℕ) : 1 ≤ chargeAll N Q w L τ T k := by
  unfold chargeAll bound
  have a : (1:ℝ) ≤ N := by exact_mod_cast s.wide
  linarith only [a,s.minCost T,show (0:ℝ) ≤ N*k by positivity]

theorem fee_le (T : Caps) (k : ℕ) :
    bound N Q w L τ T ≤ chargeAll N Q w L τ T k :=
  le_add_of_nonneg_right (by positivity)

theorem reading (h : Stat N Q L M (layers u) xs.length (cost (layers u)))
    (y : (M.conf.1.1:ℝ) ≤ τ)
    (c : RunResult M G C xs q r H T opt u (spanAt N Q) cost) (m : Mem Bool) (full : Sensor F Y) (x : Y) :
    (charge full ((M.tickets,M.conf.1.1),m,x,r):ℝ) ≤
      chargeAll N Q w L τ T (full.width x) := by
  let a := mass N Q w L T
  have v : (depth r:ℝ) ≤ 200000*a := by exact_mod_cast s.depth_bound h c
  have t : (M.tickets:ℝ) ≤ N := Nat.cast_le.mpr h.bound
  have t₁ : (N:ℝ) ≤ a := Nat.cast_le.mpr (s.low.trans (Nat.le_add_right ..))
  have d₀ : (M.conf.1.1:ℝ)+1 ≤ 2*τ := by linarith only [y,s.one]
  have u₀ := mul_le_mul v d₀ (by positivity) (by positivity)
  have u₁ := mul_le_mul (t.trans t₁) d₀ (by positivity) (by positivity)
  have u₂ := mul_le_mul_of_nonneg_right t (show (0:ℝ) ≤ full.width x by positivity)
  change ((depth r*(M.conf.1.1+1) + M.tickets*(M.conf.1.1 + full.width x+1):ℕ):ℝ) ≤
    100000000000*a*τ + N*full.width x
  push_cast
  have v₁ : 0 ≤ (a:ℝ)*τ := (Nat.cast_nonneg N).trans (s.minCost T)
  linarith only [u₀,u₁,u₂,v₁]

theorem scans (h : Stat N Q L M (layers u) xs.length (cost (layers u)))
    (y : (M.conf.1.1:ℝ) ≤ τ)
    (c : Circuit sens core d slack u (batch N w) (price N w τ) (drift L τ) M marks tips
      (spanAt N Q) steps cost)
    (a : Table (steps (layers u)) G C vecs)
    (t : Trials R G C xs) (v : u.2.2.2 = original F marks)
    (z : Shows u.2.1 (tests (steps (layers u)) vecs xs))
    (m : Mem Bool) (full : Sensor F Y) (x : Y) :
    ∃ q r H T opt, Solved M G C xs q r H T opt ∧
      fetch sens core d slack full (start N w u (M.tickets,M.conf.1.1) m x)
        (report full ((M.tickets,M.conf.1.1),m,x,r)) (chargeAll N Q w L τ T (full.width x)) := by
  obtain ⟨q,r,H,T,opt,o,g⟩ := search c s.recv a t v z (s.maxFuel h)
  exact ⟨q,r,H,T,opt,o.toSolved,r,_,g,(s.circuit_fee h).trans (s.fee_le _ _),
    s.reading h y o m full x,rfl⟩

end Frame
end Expense
end Wire
end NR15.WP
