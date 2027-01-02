import NR15.WP.Direct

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
/-- Finite search tree generated on one block assuming every lower
comparison fails. A normal child orients two *permanent* tickets and
closes the larger one. The other child borrows the pending ticket. -/
inductive Tree (g : Book R V A sens) :
    State F X → ℕ → ℕ → Col F → Ref F → ℕ → State F X → Prop
  | leaf {s i j a f k r} (w : Step g s i j a f k r) (v : Measure.split r = false) :
      Tree g s i j a f k s
  | rev {s i j a f k r t z} (w : Turn g s i j a f k r)
      (first : Tree g s (upper s (row r) j) (lower s (row r) j)
        (g.val (upper s (row r) j)) (g.target (upper s (row r) j))
        (g.weight (upper s (row r) j)) t)
      (end₁ : Returned g s (finish s t (row r) j) (row r) j)
      (second : Tree g (finish s t (row r) j) i (minId (finish s t (row r) j) (row r))
        a f (Measure.left r) z) :
      Tree g s i j a f k z
  | fwd {s i j a f k r t z} (w : Direct g s i j a f k r)
      (first : Tree g s i (minId s (row r)) (secondVal r a (g.val j)) (Measure.child r)
        (Measure.left r) t)
      (end₁ : Protect g s t (minId s (row r)) (secondVal r a (g.val j)))
      (second : Tree g t (upper t (row r) j) (lower t (row r) j) (g.val (upper t (row r) j))
        (g.target (upper t (row r) j)) (g.weight (upper t (row r) j)) z) :
      Tree g s i j a f k (finish t z (row r) j)

theorem Tree.query (t : Tree g s₀ i j a ref₀ k s₁) :
    Query g s₀ i j a ref₀ k := by
  cases t with
  | leaf w _ => exact w.toQuery
  | rev w _ _ _ => exact w.toQuery
  | fwd w _ _ _ => exact w.toQuery

theorem Tree.protect (t : Tree g s₀ i j a ref₀ k s₁) :
    Protect g s₀ s₁ j a := by
  induction t with
  | leaf w _ => exact fun _ _ _ => .refl w.fit _
  | rev w _ r _ _ ih => exact w.protect r ih
  | fwd w _ v _ _ ih =>
    have ord := w.order v
    exact w.protect v (ord.done (ih _ ord.start.lt ord.start.low))

theorem Tree.advance (t : Tree g s₀ i j a ref₀ k s₁) : Advance g s₀ s₁ i :=
  t.protect i t.query.lt t.query.low

theorem exists_tree {s₀ : State F X} {i j : ℕ} {a : Col F} {ref₀ : Ref F} {k : ℕ}
    (h : Query g s₀ i j a ref₀ k) : ∃ z, Tree g s₀ i j a ref₀ k z := by
  generalize hr : trial sens s₀ i j ref₀ k = r
  have t : Step g s₀ i j a ref₀ k r := ⟨h,hr.symm⟩
  cases hs : Measure.split r with
  | false => exact ⟨_,.leaf t hs⟩
  | true =>
    cases he : reverse r with
    | true =>
      have w : Turn g s₀ i j a ref₀ k r := ⟨t,hs,he⟩
      obtain ⟨t₁,u⟩ := exists_tree w.order.start
      have v := w.order.done u.advance
      obtain ⟨_,y⟩ := exists_tree (w.again v)
      exact ⟨_,.rev w u v y⟩
    | false =>
      have w : Direct g s₀ i j a ref₀ k r := ⟨t,hs,he⟩
      obtain ⟨t₁,u⟩ := exists_tree w.next
      obtain ⟨_,y⟩ := exists_tree (w.order u.protect).start
      exact ⟨_,.fwd w u u.protect y⟩
termination_by (live g s₀,i,j)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.right _ w.shorter)
  · have r := w.stays u.protect
    have d := (w.order u.protect).small (w.lt_j.trans h.lt) h.lt
    rcases r.loss.eq_or_lt with e|l
    · rw [e];exact Prod.Lex.right _ (Prod.Lex.left _ _ d)
    exact Prod.Lex.left _ _ l

  · exact Prod.Lex.right _ (Prod.Lex.left _ _ w.shorter)
  · exact Prod.Lex.left _ _ v.loss
end Front
end NR15.WP
