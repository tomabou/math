import NR15.WP.Turn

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
def Protect (g : Book R V A sens) (s t : State F X) (j : ℕ) (a : Col F) :=
  ∀ u, j < u → Short R a u → Advance g s t u

structure Direct (g : Book R V A sens) (s : State F X) (i j : ℕ) (a : Col F)
    (v : Ref F) (k : ℕ) (t : Measure.Answer F) : Prop extends Step g s i j a v k t where
  forked : Measure.split t = true
  fwd : reverse t = false

namespace Direct
variable (e : Direct g s₀ i j a ref₀ k result)
include e

theorem cut : Fork R V (g.val j) (secondVal result a (g.val j)) (row result) ∧
    g.lo ≤ row result := by
  have u := e.test
  rwa [Measure.Decision,ite_eq_right (by simp [e.fwd]),RankTest,ite_eq_left e.forked] at u

theorem lt_j : row result < j :=
  (Book.small e.little.mem).index e.cut.1.row e.cut.1.left

theorem mem : row result ∈ g.zone :=
  mem_pane.mpr ⟨e.cut.1.row,e.cut.2,(g.below _ e.little.mem).index e.cut.1.row e.cut.1.left⟩

theorem shorter : minId s₀ (row result) < j :=
  (e.fit.heads.low _ (Book.index e.mem)).trans_lt e.lt_j

theorem next :
    Query g s₀ i (minId s₀ (row result)) (secondVal result a (g.val j))
      (Measure.child result) (Measure.left result) := by
  refine ⟨e.fit,e.big,e.fit.chief (Book.index e.mem),e.shorter.trans e.lt,
    e.cut.1.live,e.pure,(short_drop e.cut.1).up (e.lt_j.trans e.lt).le,
    (short_drop e.cut.1).up (mem_pane.mp e.mem).2.2.le,?_,e.left,?_⟩
  · have f := e.forked
    have w := e.fwd
    rw [e.eq] at f w ⊢
    rw [← e.fit.mode]
    exact e.given.ready.child f w
  · have r := e.fwd
    rw [e.eq] at r ⊢
    rw [← e.fit.panel]
    exact e.given.next r

theorem stays (v : Protect g s₀ s₁ (minId s₀ (row result)) (secondVal result a (g.val j))) :
    Advance g s₀ s₁ j :=
  v j e.shorter ((short_drop e.cut.1).up e.lt_j.le)

theorem order (v : Protect g s₀ s₁ (minId s₀ (row result)) (secondVal result a (g.val j))) :
    Order g s₁ (row result) j := by
  have h := e.stays v
  have t := h.sealed e.little le_rfl
  have u := Book.index e.mem
  refine ⟨h.finish,u,t.mem,?_⟩
  rw [t.fixed];exact ((h.finish.heads.low _ u).trans_lt e.lt_j).ne
end Direct

theorem Direct.protect (e : Direct g s₀ i j a ref₀ k result)
    (v : Protect g s₀ s₁ (minId s₀ (row result)) (secondVal result a (g.val j)))
    (r : Returned g s₁ s₂ (row result) j) : Protect g s₀ s₂ j a :=
  fun _ y _ => ((e.stays v).up y.le).chain (r.toIndex (e.lt_j.trans y) y)

theorem Turn.protect (e : Turn g s₀ i j a ref₀ k result)
    (r : Returned g s₀ s₁ (row result) j)
    (v : Protect g s₁ s₂ (minId s₁ (row result)) a) : Protect g s₀ s₂ j a := by
  intro l h w
  have t := (w.cap _).index e.cut.1.row e.cut.1.left
  exact (r.toIndex t h).chain (v _ ((r.move.finish.heads.low _ r.order.a).trans_lt t) w)

end Front
end NR15.WP
