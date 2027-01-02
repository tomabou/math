import NR15.Panel.Scatter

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}


abbrev Selection (F : Type) := (Board × Factors F) × ListId
def lifts (x : Selection F) := x.2.1 * (extent x.1.1 * (width x.1.2+1)+1)
def across (b : Board) (D : Factors F) (i : ℕ) :=
  tab (0:F) (extent b) fun j => axis b D j i
def down (b : Board) (D : Factors F) (j : ℕ) :=
  tab (0:F) (extent b) fun i => axis b D j i
def picked (x : Selection F) :=
  reserve x.2 (across x.1.1 x.1.2) x.2.1
def shifted (x : Selection F) :=
  reserve x.2 (down x.1.1 x.1.2) x.2.1

theorem picked_at (w₁ : Entries P J) (v : i ∈ P) (h : j ∈ cols b) :
    picked ((b,D),J) i j = axis b D j i := by
  change reserve _ _ _ _ _ = _
  rw [recover w₁ _ v]
  exact tab_in _ _ (row.mp (Gate.sub b h)).1

theorem shifted_at (w₁ : Entries P J) (v : i ∈ P) (h : j ∈ rows b) :
    shifted ((b,D),J) i j = axis b D i j := by
  change reserve _ _ _ _ _ = _
  rw [recover w₁ _ v]
  exact tab_in _ _ (row.mp h).1

theorem quick_picked : Quick F lifts (picked (F:=F)) := by
  let n := fun x : Selection F × ℕ => extent x.1.1.1
  let b := fun x : Selection F × ℕ => width x.1.1.2
  have y := Quick.bind (F:=F) (fun z : (Selection F × ℕ) × ℕ => b z.1)
    (f:=fun z : (Selection F × ℕ) × ℕ => (z.1.1.1,z.2,z.1.2))
    (by circuit) (full F).cell (fun _ => rfl)
  exact scatter (J:=fun z : Selection F => z.2) (b:=fun x => extent x.1.1 * (width x.1.2+1))
    (by circuit) (table (b:=b) (n:=n) (z:=fun _ => (0:F)) (by unfold n;circuit) (by circuit) y)

theorem quick_shifted : Quick F lifts (shifted (F:=F)) := by
  let n := fun x : Selection F × ℕ => extent x.1.1.1
  let b := fun x : Selection F × ℕ => width x.1.1.2
  have y := Quick.bind (F:=F) (fun z : (Selection F × ℕ) × ℕ => b z.1)
    (f:=fun z : (Selection F × ℕ) × ℕ => (z.1.1.1,z.1.2,z.2))
    (by circuit) (full F).cell (fun _ => rfl)
  exact scatter (J:=fun z : Selection F => z.2) (b:=fun x => extent x.1.1 * (width x.1.2+1))
    (by circuit) (table (b:=b) (n:=n) (z:=fun _ => (0:F)) (by unfold n;circuit) (by circuit) y)

def slope (m : ℕ) (Y : Grid F) (J : ListId) :=
  reserve J (fun k => tab (0:F) m (fun i => Y i k)) J.1

theorem slope_at (w₁ : Entries P J) (v : k ∈ P) (h : i < m) :
    slope m Y J k i = Y i k := by rw [slope,recover w₁ _ v,tab_in _ _ h]
    
theorem quick_slope :
    Quick F (fun x : (ℕ × Grid F) × ListId => x.2.1 * (x.1.1+1))
      (fun x => slope x.1.1 x.1.2 x.2) :=
  scatter (J:=fun x : (ℕ × Grid F) × ListId => x.2) (b:=fun x => x.1.1)
    (by circuit) (tab_quick (n:=fun z : ((ℕ × Grid F) × ListId) × ℕ => z.1.1.1)
      (z:=fun _ => (0:F)) (f:=fun z => z.1.1.1.2 z.2 z.1.2) (by circuit) (by circuit) (by circuit))
end Panel
end NR15.Gate
