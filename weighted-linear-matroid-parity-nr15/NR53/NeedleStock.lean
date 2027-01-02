import NR53.NeedleIn

/-! The count of nonzero coefficients is maintained by the same push and pop operations as the stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Pile
open Finset
variable {F : Type} [Field F] {h g : Pile F} {i j k q : ℕ}
variable [DecidableEq F]

def ink (c : F) := if c ≠ 0 then 1 else (0:ℕ)
def inked (h : Pile F) := ∑ k ∈ range h.2.1, ink (h.2.2 k).2.2.1

theorem inked_push (h : Pile F) (a j : ℕ) (b : F) (x : Data F) (i : ℕ) :
    inked (add h a j b x i) = inked h + ink b := by
  simp only [inked,add,sum_range_succ,store_same]
  refine congrArg (· + ink b) (sum_congr rfl (fun k e => ?_))
  rw [store_other _ _ (mem_range.mp e).ne]

theorem inked_pop (e : 0 < h.2.1) :
    inked (pop h) + ink (top h).2.2.1 = inked h := by
  rcases h with ⟨a,_|l,v⟩
  · exact (lt_irrefl _ e).elim
  simp only [inked,pop,top,datum,Nat.add_sub_cancel,sum_range_succ]

theorem inked_le (h : Pile F) : inked h ≤ h.2.1 := by
  simpa only [sum_const,card_range,smul_eq_mul,mul_one] using!
    (sum_le_sum (s:=range h.2.1) fun i _ => (show ink (h.2.2 i).2.2.1 ≤ 1 by unfold ink; split <;> omega))

end NR53.Front.Pile
