import NR15.Census.Grow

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
open Panel
namespace Census
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}

/-- A prefix extent may occur more than once on the tape. -/
abbrev Scan := (Spec × Board) × Meter × ℕ × ℕ
def scan (u : Spec) (b : Board) (a : Meter) (m h : ℕ) : Scan := ((u,b),a,m,h)
def option (s : Scan) (j : ℕ) :=
  if Horizon.cutAt s.1.2 s.2.1 j = s.2.2.1 then Horizon.credit s.1.1 s.2.1 j
  else Horizon.space s.1.1
def search (s : Scan) : ℕ → ℕ
  | 0 => Horizon.space s.1.1
  | n+1 => min (search s n) (option s n)
def fee (s : Scan) := search s (s.2.2.2+2)

theorem quick_fee : Quick F (fun s : Scan => s.2.2.2+2) fee := by
  refine Quick.loop (F:=F) (b:=fun s : Scan => s.2.2.2+2) (s:=search) (n:=fun s => s.2.2.2+2) (d:=fun _ => 0)
    (r:=fun v => min v.2 (option v.1.1 v.1.2)) (by circuit)
    (Quick.fixed _ (by simp only [search]; circuit))
    (Quick.fixed _ (by circuit)) (fun _ _ _ => rfl) (by simp)

theorem search_le (s : Scan) (l : j < n) : search s n ≤ option s j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [search]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with e|e
    · rw [e];exact min_le_right ..
    exact (min_le_left ..).trans (ih e)

theorem charge_le (z : j ≤ tests t+1) (e : m = Horizon.cutAt b a₀₀ j) :
    fee (scan u b a₀₀ m (tests t)) ≤ Horizon.credit u a₀₀ j := by
  unfold fee
  refine (search_le (j:=j) _ (show j < tests t+2 by omega)).trans ?_
  simp only [option,scan,e,↓reduceIte,le_refl]

theorem le_search (s : Scan) (z : r ≤ Horizon.space s.1.1)
    (e : ∀ j < n, Horizon.cutAt s.1.2 s.2.1 j = s.2.2.1 → r ≤ Horizon.credit s.1.1 s.2.1 j) :
    r ≤ search s n := by
  induction n with
  | zero => exact z
  | succ n ih =>
    rw [search]
    refine le_min (ih (fun j h => e _ (by omega))) ?_
    unfold option; split
    · next h => exact e n (Nat.lt_succ_self _) h
    exact z

end Census
end NR15.Gate
