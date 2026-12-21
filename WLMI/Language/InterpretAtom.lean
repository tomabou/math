import WLMI.Language.Instructions

/-! # Exact value and duration of an erased primitive -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {K L X X' Y Y' Z Z' U U' : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'} {G : Link U U'} {n : ℕ}

variable {R : K → L → Prop}

theorem ticks_exact {f : X → Y} (a : Atom K f) :
    (instruction a).ticks = a.ticks := by cases a <;> rfl

theorem Atomic.erased {f : X → Y} {g : X' → Y'} {a : Atom K f} {b : Atom L g}
    (h : Atomic (base R) I J a b) (x : X) :
    (instruction a).apply (I.repr x) = J.repr (K:=K) (f x) := by
  cases h <;> first | rfl | skip
  all_goals
    try simp only [instruction,Instruction.apply,base,pair,includeScalar_self,Value.fst,
      Value.snd,Value.scalar]
  all_goals try rfl
  case pop => cases x <;> rfl
  case read =>
    change Value.read x.2.val (.array fun i => J.repr (K:=K) (x.1 i)) = _
    simp [Value.read]
  case feq =>
    change Value.bit (decide (x.1.val = x.2.val)) = Value.bit (decide (x.1 = x.2))
    simp [Fin.ext_iff]
  case inside n =>
    change (if x < n then Value.full (.nat x) else Value.empty) = _
    by_cases hi : x < n <;> simp only [hi,↓reduceIte] <;> rfl
  case separate m n =>
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective x
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i =>
      have hi : (Twin.same.repr (K:=K) (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n))).natural < m :=
        i.isLt
      rw [ite_eq_left hi]
      rfl
    | inr i =>
      change (if m+i.val < m then Value.left (.nat (m+i.val)) else
        Value.right (.nat (m+i.val-m))) = Value.right (.nat i.val)
      simp

end WLMI.Twin
