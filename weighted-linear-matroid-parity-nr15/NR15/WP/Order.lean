import NR15.WP.Local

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
/-- An invocation of the nontrivial comparison. The order is computed
after the two class representatives have been read. -/
def upper (s : State F X) (i j : ℕ) := max (minId s i) (minId s j)
def lower (s : State F X) (i j : ℕ) := min (minId s i) (minId s j)

structure Order (g : Book R V A sens) (s : State F X) (i j : ℕ) : Prop where
  fit : Fit g s
  a : i ∈ g.domain
  b : j ∈ g.domain
  sep : minId s i ≠ minId s j

namespace Order
variable (ord : Order g s₀ i j)
include ord
theorem orient :
    (upper s₀ i j = minId s₀ i ∧ lower s₀ i j = minId s₀ j) ∨
    (upper s₀ i j = minId s₀ j ∧ lower s₀ i j = minId s₀ i) := by
  rcases le_total (minId s₀ i) (minId s₀ j) with h|h
  · exact .inr ⟨max_eq_right h,min_eq_left h⟩
  exact .inl ⟨max_eq_left h,min_eq_right h⟩

theorem top : Chief g s₀ (upper s₀ i j) := by
  rcases ord.orient with h|h <;> rw [h.1]
  · exact ord.fit.chief ord.a
  exact ord.fit.chief ord.b

theorem bot : Chief g s₀ (lower s₀ i j) := by
  rcases ord.orient with h|h <;> rw [h.2]
  · exact ord.fit.chief ord.b
  exact ord.fit.chief ord.a

theorem start : Main g s₀ (upper s₀ i j) (lower s₀ i j) := by
  apply entry ord.fit ord.top ord.bot
  unfold upper lower;have h := ord.sep;omega

theorem small (u : i < k) (v : j < k) : upper s₀ i j < k :=
  max_lt ((ord.fit.heads.low _ ord.a).trans_lt u) ((ord.fit.heads.low _ ord.b).trans_lt v)
end Order

def finish (s t : State F X) (i j : ℕ) :=
  merge t (upper s i j) (lower s i j)

structure Returned (g : Book R V A sens) (s t : State F X) (i j : ℕ) : Prop where
  order : Order g s i j
  move : Advance g s t (upper s i j+1)
  join : minId t i = minId t j
  loss : live g t < live g s

theorem Order.done (e : Order g s₀ i j) (v : Advance g s₀ s₁ (upper s₀ i j)) :
    Returned g s₀ (finish s₀ s₁ i j) i j := by
  obtain ⟨r,t,_,w⟩ := closed v e.top e.bot e.start.lt
  refine ⟨e,r,?_,w.trans_le v.loss⟩
  unfold finish
  rw [← r.stable e.a,← r.stable e.b]
  rcases e.orient with h|h
  · rw [← h.1,← h.2];exact t
  rw [← h.1,← h.2];exact t.symm

theorem Returned.toIndex (e : Returned g s₀ s₁ i j) (u : i < k) (v : j < k) :
    Advance g s₀ s₁ k := e.move.up (e.order.small u v)

theorem Returned.rel (e : Returned g s₀ s₁ i j) :
    label s₁ j = label s₁ (minId s₁ i) :=
  (e.move.finish.labels e.order.b (e.move.finish.present _ e.order.a)).mpr
    (e.join.symm.trans (e.move.finish.heads.fixed _ e.order.a).symm)

end Front
end NR15.WP
