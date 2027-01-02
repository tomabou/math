import NR15.Chain.Rule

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


structure Stage (p : Mouth.Scale) (χ : Fin n → Bool) (b H N h J : ℕ) : Prop
    extends Shape p χ b H N h J where
  room : H ≤ 2*p.1.2

namespace Stage
variable (y₀ : Stage p χ b H N h J)
include y₀

theorem slots (j₀ : t ≤ H) (e : d ≤ H) : Volume.Space p χ n d t H N h J :=
  ⟨⟨le_rfl,fun _ j _ _ => j.isLt⟩,y₀.pos,y₀.height,j₀,y₀.wide,y₀.tall,e.trans y₀.tall,
    (min_le_left ..).trans (e.trans (Nat.le_mul_of_pos_right H y₀.height)),
    .inl (e.trans y₀.room),y₀.slab,y₀.cut⟩

theorem pipe (w₀ : Covered δ p χ b t H N h J Q G s S)
    (e : d ≤ H) (q : Window W w R o d) :
    Window (Signals G W) (Handoff.use s n d (stripe w n o d)) R 0 d ∧
    Journal.PaidAt δ (ask s n d (stripe w n o d))
      (bid δ N H (Q + n*d)) := by
  obtain ⟨e₁,e₂⟩ := w₀.grid (y₀.slots w₀.fits e) q.read le_rfl
  refine ⟨?_,e₂⟩
  intro k e i
  rw [zero_add]
  exact e₁ i i.isLt _ e

end Stage

theorem difference {g : Mem Bool} (w₀ : Marked S f) (w₁ : Marked E g) :
    Marked (S \ E) (diff n f g) := by
  intro i
  rw [diff,tab_in _ _ i.isLt,Bool.and_eq_true,Bool.not_eq_true']
  simp only [Set.mem_sdiff,w₀ i,← w₁ i,Bool.not_eq_true]


end NR15.Chain
