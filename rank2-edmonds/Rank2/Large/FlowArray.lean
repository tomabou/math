import Rank2.Large.Gather

/-! Visit every address and record its result once, retaining the
computed key labels for the continuation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Finset Run

namespace Flow
variable {I K α : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {A : Wire} {x : A K} {h : K → ℕ} {w H : ℕ}

def array (f : I → Flow A A α) (d : I → α) : List I → Flow A A (I → α)
  | [] => ret d
  | i::l => (f i).bind fun a =>
    (array f d l).bind fun r => note (.addr i) (Function.update r i a)

theorem array_spec {f : I → Flow A A α} {P : I → α → Prop}
    (hf : ∀ i, ∃ a, P i a ∧ Holds (f i) h x x a w H) (d : I → α) (l : List I) :
    ∃ r, (∀ i ∈ l, P i (r i)) ∧ Holds (array f d l) h x x r (l.length*(w+1)) H := by
  induction l with
  | nil =>
    refine ⟨d,by simp,?_⟩
    rw [array]
    exact Holds.weaken (ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons i l ih =>
    obtain ⟨r,hr,hw⟩ := ih
    obtain ⟨a,ha,hu⟩ := hf i
    rw [array,List.length_cons,Nat.succ_mul]
    have hn : Meets ((Code.addr i : Code A _).run h x) i 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨Function.update r i a,?_,Holds.weaken
      (Holds.bind hu (Holds.bind hw (note_spec hn _))) (by omega) (by omega)⟩
    intro j hj
    by_cases he : j = i
    · subst j; simpa using ha
    · rw [Function.update_of_ne he]
      exact hr _ ((List.mem_cons.mp hj).resolve_left he)

def every (f : I → Flow A A α) (d : I → α) := array f d univ.toList

theorem every_spec {f : I → Flow A A α} {P : I → α → Prop}
    (hf : ∀ i, ∃ a, P i a ∧ Holds (f i) h x x a w H) (d : I → α) :
    ∃ r, (∀ i, P i (r i)) ∧ Holds (every f d) h x x r (Fintype.card I*(w+1)) H := by
  simpa only [every,length_toList,card_univ,mem_toList,mem_univ,true_implies] using
    array_spec hf d univ.toList

end Flow

end Rank2.Large
