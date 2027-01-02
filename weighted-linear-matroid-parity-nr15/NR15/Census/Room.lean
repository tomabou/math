import NR15.Panel.Past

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

/-- The unscaled counter r pays new rows, new black rows and new black sites. -/
structure Room (N Q M q r : ℕ) (b : Board) (w : Mem ℕ) (lo hi : ℕ) : Prop where
  all : (outputs b lo hi).card * Q ≤ M * Q + r
  row : (heavy b lo hi).card * N ≤ q * N + r
  col : (black b w lo hi).card * N ≤ q * N + r

def Ready (N Q M q r : ℕ) (b : Board) (w : Mem ℕ) (d : Split) :=
  ∀ j < d.1, Room N Q M q r b w (bar d j) (bar d (j+1))

theorem restart (g : Sliced M q b w d) (N Q : ℕ) : Ready N Q M q 0 b w d := by
  intro j l
  have e := g j l
  exact ⟨Nat.mul_le_mul_right _ e.all,Nat.mul_le_mul_right _ e.row,Nat.mul_le_mul_right _ e.col⟩

structure Size (N Q M q L : ℕ) : Prop where
  narrow : Q ≤ N
  pos : 0 < Q
  scale : 0 < L
  all : N ≤ L*M
  dark : Q ≤ L*q

theorem twice {l x y a : ℕ} (v : l*x ≤ y*x+r) (w : 0 < x) (z : 0 < L)
    (h : L*r ≤ a*x) (g : a ≤ L*y) : l ≤ 2*y := by
  have h₁ : L*r ≤ L*(y*x) := by
    rw [← mul_assoc];exact h.trans (Nat.mul_le_mul_right _ g)
  have h₂ := Nat.le_of_mul_le_mul_left h₁ z
  have y₁ : l*x ≤ 2*y*x := v.trans (by rw [mul_assoc,two_mul];exact Nat.add_le_add_left h₂ _)
  exact Nat.le_of_mul_le_mul_right y₁ w

theorem Ready.sliced (v : Ready N Q M q r b w d) (a₁ : Size N Q M q L)
    (h : L*r ≤ N*Q) : Sliced (2*M) (2*q) b w d := by
  intro j l
  have z := v j l
  have p₁ := a₁.pos.trans_le a₁.narrow
  exact ⟨twice z.all a₁.pos a₁.scale h a₁.all,
    twice z.row p₁ a₁.scale (h.trans_eq (mul_comm _ _)) a₁.dark,
    twice z.col p₁ a₁.scale (h.trans_eq (mul_comm _ _)) a₁.dark⟩

end Census
end NR15.Gate
