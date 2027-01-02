import NR15.Alight.Volume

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

structure Works (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ)
    (δ : ℝ) (k : ℕ) (τ : ℝ) (sens : Sensor F X) (x : X) : Prop where
  close : Close (baseN f) (baseQ f) (heap f) b D w
  normal : Normal b w
  fees : Quoted f D δ k τ
  localFee : (sens.width x:ℝ) ≤ τ

namespace Works
variable (hWorks : Works f₀ b D w δ k τ sens x₀)
    (hSeg : Segment b lo hi) (hSeen : Shown b D lo hi (sens.value x₀)) (hPast : Passed b D lo K)
include hWorks hSeg hSeen hPast

theorem ready :
    let z := scene (raw f₀ b D x₀ w lo K) hi
    Sponsor.Ready (scope b lo hi) (thick b lo hi) (length (baseQ f₀) b w)
      (value b D w) (hit b D w) (probe sens) (test F X) (charge F X δ k) z
        (estimate f₀ b D w lo hi τ) := by
  let x := raw f₀ b D x₀ w lo K
  have e : (probe sens).edge x = wire b w lo (sens.value x₀) := hWorks.normal.edge
  have g₀ := budget_local (S:=scope b lo hi) (b:=b) hWorks.fees.heap hWorks.localFee hWorks.fees.base
    (total f₀ b D w lo hi)
  refine ⟨hWorks.close.interval hSeg,hWorks.normal.long.symm,?_,?_,g₀,?_⟩
  · change Sponsor.SetUp _ _ _ ((probe sens).edge x) _ _ _ _
    rw [e];exact hWorks.close.depth hSeg _
  · change Sponsor.Results _ _ ((probe sens).edge x) _ _
    rw [e];exact results _ hWorks.close.firm hWorks.close.high hSeg.basic hSeen
  intro t h p L g _ m
  refine ⟨bundle (job x hi t L p),_,bills hWorks.normal hWorks.close.fit hWorks.fees m,le_rfl,g₀,?_⟩
  change Sponsor.Supplied _ _ ((probe sens).edge x) _ _ _ _ _
  rw [e];exact supplied hWorks.normal hWorks.fees.pos hWorks.close.firm hPast hSeen

theorem obtained :
    ∃ U : Mem ℕ,
      Sponsor.invoice (probe sens) (test F X) (charge F X δ k)
        (scene (raw f₀ b D x₀ w lo K) hi) U
          ((↑(2*heap f₀+5):ℝ)*estimate f₀ b D w lo hi τ+1) ∧
        ∀ i ∈ scope b lo hi, U i = value b D w i+1 :=
  (hWorks.ready hSeg hSeen hPast).complete

end Works

theorem bill_invoice (sens : Sensor F X) (a₁ : 0 < δ) (k : ℕ) :
    Bill F (Sponsor.invoice (probe sens) (test F X) (charge F X δ k)) :=
  Sponsor.bill_invoice _ _ (bill_charge _ a₁ k)

end Alight
end NR15.Gate
