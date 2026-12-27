import WLMI.ThreadBits.SurveyTyped

/-! # The leaves of the masked-sum calculus -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


private theorem clean_atomic {f : X → Y} {f' : X' → Y'}
    {A : Atom K f} {B : Atom K f'} (h : Twin.Atomic (shadow C) I J A B)
    (hb : basic (Twin.instruction A)) : On C I J (.atom A) 0 := by
  intro k b w hw hv hk x hx
  constructor
  · apply C.free; cases h <;> first | rfl | solve | cases hb
  rw [Cmd.run,Nat.add_zero]
  cases h <;> first
    | exact good_nat | exact good_bit | exact good_int | exact good_real | exact good_empty
    | exact hx | exact hx.first | exact hx.second | exact good_some.mpr hx
    | exact good_left.mpr hx | exact good_right.mpr hx | skip
  case emptyList => exact good_stack.mpr (by simp)
  case push =>
    apply good_stack.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx.first
    · exact good_stack.mp hx.second z hz
  case pop =>
    cases x with
    | nil => exact good_empty
    | cons u us =>
      apply good_some.mpr
      have g := good_stack.mp hx
      exact (g _ (List.mem_cons_self)).pair
        (good_stack.mpr fun v he => g v (List.mem_cons_of_mem _ he))
  case read => exact good_array.mp hx.first _
  case inside =>
    simp only [Twin.opt]
    split <;> first | exact good_empty | exact good_some.mpr good_nat
  case separate =>
    unfold Twin.sum
    dsimp only
    cases finSumFinEquiv.symm x <;> first | exact good_left.mpr good_nat | exact good_right.mpr good_nat
  case kzero => simp only [shadow,Twin.base,Twin.includeScalar_self,good_field,mul_zero]; exact C.g.zero _
  case kone => simp only [shadow,Twin.base,Twin.includeScalar_self,good_field,mul_one]; exact hv
  all_goals cases hb

theorem Rated.basic {o : Instruction} (h : basic o) : Rated C (.atom o) 0 := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.atom.injEq,reduceCtorEq] at he
  case atom ha => subst o; exact clean_atomic ha h

theorem Rated.add (C : Machine K) : Rated C (.atom .kadd) 1 := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.atom.injEq,reduceCtorEq] at he
  case atom ha =>
    cases ha <;> try cases he
    intro k b w hw hv hk x hx
    refine ⟨C.free rfl,?_⟩
    simp only [Cmd.run,Twin.pair,shadow,Twin.base,Twin.includeScalar_self,
      good_prod,good_field,mul_add] at hx ⊢
    exact C.g.plus hx.1 hx.2

theorem Rated.sub (C : Machine K) : Rated C (.atom .ksub) 1 := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.atom.injEq,reduceCtorEq] at he
  case atom ha =>
    cases ha <;> try cases he
    intro k b w hw hv hk x hx
    refine ⟨C.free rfl,?_⟩
    simp only [Cmd.run,Twin.pair,shadow,Twin.base,Twin.includeScalar_self,
      good_prod,good_field,mul_sub] at hx ⊢
    rw [sub_eq_add_neg]; exact C.g.plus hx.1 (C.g.neg hx.2)

end WLMI.ThreadBits.Scanning
