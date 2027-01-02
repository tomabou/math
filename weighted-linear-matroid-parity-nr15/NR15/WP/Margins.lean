import NR15.WP.Mask

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

variable {g : Book R V A sens} {u₀ u₁ u₂ : ℕ}
open Measure (row reverse trim secondVal)
variable {y₀ : ℕ → Z × Hub F}
theorem Step.labor (e : Step g s₀ i j a ref₀ k result) :
    labor g k result + Measure.left result ≤
      k+1+2*Measure.extra result+2*g.amt := by
  have w := e.toll
  unfold Front.labor;omega

theorem Step.load (e : Step g s₀ i j a ref₀ k result) :
    Measure.extra result ≤ g.weight i+1 ∧ Measure.extra result ≤ g.weight j+1 := by
  rw [e.extra]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  next v =>
    have w : g.weight i = g.weight j := by
      unfold Book.weight Book.panel; rw [e.common v]
    rw [w];exact ⟨le_rfl,le_rfl⟩

theorem Step.cash (e : Step g s₀ i j a ref₀ k result) :
    Front.labor g k result + 5*g.amt ≤ allowance g s₀ i k s₀ := by
  have t := e.labor
  have v := e.load.1
  unfold allowance coin
  omega

theorem Turn.cash (e : Turn g s₀ i j a ref₀ k result)
    (v : Advance g s₀ s₁ (upper s₀ (row result) j))
    (z : Advance g (finish s₀ s₁ (row result) j) s₂ i) :
    labor g k result +
    (allowance g s₀ (upper s₀ (row result) j) (g.weight (upper s₀ (row result) j)) s₁ +
        6*g.amt + g.amt +
      (g.amt + allowance g (finish s₀ s₁ (row result) j) i (Measure.left result) s₂ +
        g.amt) + g.amt) + 20*g.amt ≤ allowance g s₀ i k s₂ := by
  have t := e.labor
  have y := e.order.bill v
  have u := (e.order.done v).move.bill z
  have w : Measure.extra result = 0 := by
    have c := e.rev
    have b : Measure.coeff result = 0 := by
      rw [e.eq] at c ⊢
      exact Measure.reverse_zero _ _ c
    rw [e.extra,ite_eq_left b]
  unfold allowance coin at *
  omega

theorem Direct.cash (e : Direct g s₀ i j a ref₀ k result)
    (h : Protect g s₀ s₁ (minId s₀ (row result)) (secondVal result a (g.val j)))
    (z : Advance g s₁ s₂ (upper s₁ (row result) j)) :
    labor g k result +
    (g.amt + allowance g s₀ i (Measure.left result) s₁ + g.amt + g.amt +
      (allowance g s₁ (upper s₁ (row result) j) (g.weight (upper s₁ (row result) j)) s₂ +
         6*g.amt) + g.amt) + 20*g.amt ≤ allowance g s₀ i k (finish s₁ s₂ (row result) j) := by
  have t := e.labor
  have r := e.stays h
  have l := e.load.2
  have y := (e.order h).bill z
  have u := r.bill ((e.order h).done z).move
  have a := (e.order h).high (r.sealed e.little le_rfl) e.lt_j
  rw [a] at y ⊢
  unfold allowance coin at *
  omega

end Front
end NR15.WP
