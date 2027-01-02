import NR15.WP.Margins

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
/-- The suppressed path still executes every A operation, including
all its speculative unions and both children at a split. -/
theorem Tree.quiet (v : Tree g s₀ i j a ref₀ k s₁) (h : Mask chan y₀) :
    Quiet g bound chan y₀ s₀ i j ref₀ k s₁ := by
  induction v with
  | @leaf s i j a f k r w t =>
    intro d l
    rw [← w.eq]
    unfold childJobs
    dsimp only
    rw [ite_eq_right (by simp [t])]
    refine ⟨_,h.endCall,?_⟩
    exact Nat.le_trans (by omega) w.cash
  | @rev s i j a f k r t z w u v y ih₁ ih₂ =>
    intro d l
    rw [← w.eq]
    let L := post (endCall F) :: l
    let J := post (nextCall F) :: repeatJob i (row r) f (Measure.left r) :: L
    have a := (ih₁.mute h u.query).ask w.order h d J
    have b := (ih₂.mute h y.query).borrow (j:=row r) h d L
    have c := ((a.chain h.next h).chain b h).chain h.endCall h
    unfold childJobs
    dsimp only
    rw [ite_eq_left w.forked,ite_eq_left w.rev]
    exact ⟨_,c,le_trans (Nat.le_add_right _ _) (w.cash u.advance y.advance)⟩
  | @fwd s i j a f k r t z w u v y ih₁ ih₂ =>
    intro d l
    rw [← w.eq]
    let L := post (endCall F) :: l
    let J := post (nextCall F) :: ask F (row r) j :: L
    have a := (ih₁.mute h u.query).borrow (j:=row r) h d J
    have b := (ih₂.mute h y.query).ask (w.order v) h d L
    have c := ((a.chain h.next h).chain b h).chain h.endCall h
    unfold childJobs
    dsimp only
    rw [ite_eq_left w.forked,ite_eq_right (by simp [w.fwd])]
    exact ⟨_,c,le_trans (Nat.le_add_right _ _) (w.cash v y.advance)⟩

end Front
end NR15.WP
