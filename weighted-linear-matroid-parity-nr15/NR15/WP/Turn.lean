import NR15.WP.Order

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
theorem rev_out {w : Measure.Test F X}
    (c : Measure.Ready sens w R V γ rows mn mx s i a b β η)
    (h : reverse (Measure.select sens w) = true) :
    s (row (Measure.select sens w)) ≠ s i := by
  rw [Measure.select] at h ⊢
  split at h
  · exact False.elim (Bool.false_ne_true h)
  next u =>
    have v : Measure.top w < Measure.found w := of_decide_eq_true h
    rw [ite_eq_right u]
    change s (max (Measure.top w) (Measure.found w) - 1) ≠ _
    rw [max_eq_right v.le]
    exact (c.amax.found (Nat.zero_le _ |>.trans_lt v)).2.2

structure Turn (g : Book R V A sens) (s : State F X) (i j : ℕ) (a : Col F)
    (v : Ref F) (k : ℕ) (t : Measure.Answer F) : Prop extends Step g s i j a v k t where
  forked : Measure.split t = true
  rev : reverse t = true

namespace Turn
variable (e : Turn g s₀ i j a ref₀ k result)
include e

theorem cut : Fork R V (trim result a) (g.val j) (row result) ∧
    g.lo ≤ row result := by
  have u := e.test
  rwa [Measure.Decision,ite_eq_left e.rev,RankTest,ite_eq_left e.forked] at u

theorem lt_i : row result < i :=
  (e.low.cap _).index e.cut.1.row e.cut.1.left

theorem mem : row result ∈ g.zone :=
  mem_pane.mpr ⟨e.cut.1.row,e.cut.2,(e.top.cap _).index e.cut.1.row e.cut.1.left⟩

theorem sep : label s₀ (row result) ≠ label s₀ j := by
  rw [e.eq]
  exact rev_out e.given.ready (by rw [← show result = Measure.select _ _ from e.eq];exact e.rev)

theorem order : Order g s₀ (row result) j :=
  ⟨e.fit,Book.index e.mem,e.little.mem,mt
    (e.fit.labels (Book.index e.mem) e.little.mem).mpr e.sep⟩

theorem shorter : upper s₀ (row result) j < i :=
  e.order.small e.lt_i e.lt

theorem again (u : Returned g s₀ s₁ (row result) j) :
    Query g s₁ i (minId s₁ (row result)) a ref₀ (Measure.left result) := by
  have mv := u.toIndex e.lt_i e.lt
  have r := Book.index e.mem
  refine ⟨mv.finish,mv.sealed e.big le_rfl,mv.finish.chief r,
    (mv.finish.heads.low _ r).trans_lt e.lt_i,e.nonzero,e.colored,e.low,e.top,
    e.stores,e.left,?_⟩
  have z : Beyond (panel s₀ (tone s₀ i)) (Measure.left result) a (label s₀) j := by
    have h := e.rev
    rw [e.eq] at h ⊢
    exact e.given.again h
  rw [e.fit.panel] at z
  intro t v b w
  have l := g.window.lists (g.ink i) t v
  exact (mv.seen (Book.index (g:=g) l) e.little.mem (z t v b w)).trans u.rel
end Turn

end Front
end NR15.WP
