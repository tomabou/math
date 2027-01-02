import NR15.Panel.Push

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
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}

/-- A full page is charged to the rows that have passed through it. -/
structure Prices (k : ℕ) (δ : ℝ) (N M q σ m K : ℕ) (φ ψ : ℝ) : Prop where
  small : σ ≤ N
  base : 4*(N:ℝ)+1 ≤ φ
  slope : 0 ≤ ψ
  price : ∀ l, σ < l → l ≤ σ+K → RunFits k δ M q m l (φ + l*ψ)

def charge (φ ψ : ℝ) (σ l : ℕ) := φ + if σ < l then l*ψ else 0

theorem Prices.floor (p : Prices k δ N M q σ m K φ ψ) (l : ℕ) :
    4*(N:ℝ)+1 ≤ charge φ ψ σ l := by
  refine p.base.trans (le_add_of_nonneg_right ?_)
  split
  · exact mul_nonneg (by positivity) p.slope
  exact le_rfl

theorem payment (φ ψ : ℝ) (σ l : ℕ) :
    charge φ ψ σ l + ((if σ < l then 0 else l : ℕ):ℝ)*ψ = φ+l*ψ := by
  unfold charge
  split <;> simp

def applyOne (σ m : ℕ) (b : Board) (w : Mem ℕ) (lo hi : ℕ)
    (a : Page F) (z : Tools F) : Portion F := (cool σ m b w lo hi a,z)
def count (a : Page F) (mask : Mem Bool) (lo hi : ℕ) :=
  len a + (pivot mask lo hi).1

theorem pricing (p : Prices k δ N M q σ m K φ ψ) (e : Within M q c w lo hi)
    (f : extent c ≤ N) (h : hi ≤ extent c) (a₃ : Good σ a₁)
    (y₁ : (pivot mask lo hi).1 ≤ K) (y₂ : (pivot mask lo hi).1 ≤ N) :
    let z := applyOne σ m c w lo hi a₁ (tools n mask s₀ payload)
    renew k δ z (drained (push z)) (charge φ ψ σ (count a₁ mask lo hi)) := by
  dsimp only
  have t₁ := p.floor (count a₁ mask lo hi)
  have t₂ : (extent c:ℝ)+1 ≤ charge φ ψ σ (count a₁ mask lo hi) :=
    le_trans (by have f' : (extent c:ℝ) ≤ N := by exact_mod_cast f
                 linarith) t₁
  have g₁ := a₃.2.trans p.small
  refine ⟨le_trans ?_ t₁,?_⟩
  · change ((len a₁+(pivot mask lo hi).1+extent c+hi : ℕ):ℝ)+1 ≤ _
    exact_mod_cast (show len a₁ + (pivot mask lo hi).1 + extent c + hi + 1 ≤ 4*N+1 by omega)
  let z := applyOne σ m c w lo hi a₁ (tools n mask s₀ payload)
  exact passes (a₁:=append (args z)) e t₂ fun r => by
    change σ < count a₁ mask lo hi at r
    rw [charge,ite_eq_left r]
    exact p.price _ r (Nat.add_le_add a₃.2 y₁)

end Panel
end NR15.Gate
