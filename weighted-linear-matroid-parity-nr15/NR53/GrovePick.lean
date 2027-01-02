import NR53.GroveOrder

/-! An implementation only has to find the unique immediate nonbinary child carrying more than half the marked rows, if there is one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I} 
  {u v w : K × Bool} {h : Grove M A B b}

def tooBig (M : Finset I) (B : K → Finset I) (x y : K) :=
  (B x ∩ M).card < (B y ∩ M).card * 2

structure Main (M : Finset I) (B : K → Finset I) (b : K → Bool) (t : K → Option K) : Prop where
  picks : ∀ x, Picks M B b x (t x)
  heavy : ∀ x y, t x = some y → tooBig M B x y

theorem main (h : Grove M A B b) : ∃ t, Main M B b t := by
  have k (x : K) : ∃ c, Picks M B b x c ∧ ∀ y, c = some y → tooBig M B x y := by
    obtain ⟨_|y,w⟩ := h.choose x
    · exact ⟨none,w,by simp⟩
    by_cases e : tooBig M B x y
    · exact ⟨some y,w,fun z p => Option.some.inj p ▸ e⟩
    refine ⟨none,fun z d => ?_,by simp⟩
    have u := le_of_not_gt e
    rcases w.2 z d with rfl|g|g
    · exact u
    · exact (Nat.mul_le_mul_right _ (card_le_card (inter_subset_inter_right g.1))).trans u
    exact g.2
  choose t r g using k
  exact ⟨t,r,g⟩

theorem Main.direct_iff {t : K → Option K} (p : Main M B b t) (d : direct M B b z x) :
    t x = some z ↔ tooBig M B x z := by
  refine ⟨p.heavy x z,fun u => ?_⟩
  have c := p.picks x
  cases e : t x with
  | none =>
    rw [e] at c
    exact (not_le_of_gt u (c _ d.1)).elim
  | some y =>
    rw [e] at c
    rcases c.2 z d.1 with rfl|s|s
    · rfl
    · exact (d.2 ⟨_,s,c.1⟩).elim
    exact (not_le_of_gt u s.2).elim

end Grove
end NR53.Packing
