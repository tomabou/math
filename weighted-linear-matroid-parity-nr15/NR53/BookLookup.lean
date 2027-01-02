import NR53.BookRows

/-! The page overlay changes only the two selected masks and the test side. The unused physical directions retain their owner and original price. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

variable {b : Bool} {i : ℕ}

section
omit [Field F] [DecidableEq F]
theorem axis_at (h : i < (sheet a).1) :
    (refresh a r b).2 i = axis a r b i := tab_in _ _ h

theorem used (h : i < (sheet a).1) :
    (refresh a r b).used i = chosen a r i := by rw [Deck.used,axis_at h]; rfl

theorem row (h : i < (sheet a).1) :
    (refresh a r b).row i = if i = size a+1 then b else (sheet a).row i := by
  rw [Deck.row,axis_at h];rfl

theorem flex (h : i < (sheet a).1) :
    (refresh a r b).flex i = (sheet a).flex i := by rw [Deck.flex,axis_at h]; rfl

theorem owner (h : i < (sheet a).1) :
    (refresh a r b).owner i = (sheet a).owner i := by rw [Deck.owner,axis_at h]; rfl

theorem grade (h : i < (sheet a).1) :
    (refresh a r b).grade i = (sheet a).grade i := by rw [Deck.grade,axis_at h]; rfl

theorem bypass (h : i < (sheet a).1) :
    (refresh a r b).bypass i = (sheet a).bypass i := by rw [Deck.bypass,axis_at h]; rfl

theorem num (h : i < (sheet a).1) :
    (refresh a r b).num i = (sheet a).num i := by rw [Deck.num,axis_at h]; rfl

theorem used_root (e : (sheet a).1 = size a) (q : ∀ j < size a, (selector a j).1 = 0)
    (h : i < (sheet a).1) :
    (refresh a r b).used i = (sheet a).used i := by
  rw [used h]
  simp [chosen,q i (h.trans_eq e)]

end

theorem child_at (h : i < size a) :
    (data a r).2.2.1 i = child a i := tab_in _ _ h

end Book
end NR53.Recovery
