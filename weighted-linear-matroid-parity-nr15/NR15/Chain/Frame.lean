import NR15.Chain.Prepared

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}


def output (u : New F n) (m₀ : Mem ℕ) (t : ℕ) := ans u.state m₀ t

structure Loaded (x : Task F) (a₀ : Old F n) (b₀ : New F n)
    (b R d : ℕ) (S E : Set (Fin n)) : Prop where
  size : axes x = n
  rows : dark x = b
  half : split x = d
  field : See b S (hub b₀) (surface a₀ b₀) x.2.2.1
  wave : Window b₀.rows x.2.2.2 R x.1.2.2 d
  mask : Marked (S \ E) (added x)

theorem transmission (q : Covered δ p χ b t H N h J Q G (report x (output b₁ m₀ t)) E)
    (s₀ : Stage p χ b H N h J)
    (w₀ : Effect b χ a₀ a₁ b₀ b₁ E m₀ L G t) (m : E ⊆ S)
    (e : Loaded x a₀ b₀ b R d S E) (u₀ : d ≤ H) :
    let y := output b₁ m₀ t
    let a := next x y
    Prepared δ x y (fee δ N H Q p S E d) ∧
    See b S (hub b₁) (surface a₁ b₁) a.2.2.1 ∧
    Window b₁.rows a.2.2.2 R 0 d := by
  have z₁ := w₀.seen
  rw [w₀.table] at z₁
  obtain ⟨c₁,c₂⟩ := Handoff.bridge q e.mask e.field (w₀.advance m) z₁
  obtain ⟨p₁,p₂⟩ := s₀.pipe q u₀ e.wave
  let y := output b₁ m₀ t
  refine ⟨prepare q e.size e.half u₀ ?_ ?_,?_,?_⟩
  · unfold changes
    rw [e.rows]
    exact c₂
  · unfold segment
    rw [e.size,e.half]
    exact p₂
  · change See b S (hub b₁) (surface a₁ b₁) (Handoff.cross (changes x y))
    rw [w₀.table,changes,e.rows]
    exact c₁
  · change Window b₁.rows
      (Handoff.use (report x y) (axes x) (split x) (segment x)) R 0 d
    rw [w₀.costs,segment,e.size,e.half]
    exact p₁


end NR15.Chain
