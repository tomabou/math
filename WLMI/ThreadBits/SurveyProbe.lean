import WLMI.ThreadBits.SurveyClean

/-! # The actual inner products in the decision tree -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


def Testable (C : Machine K) (a : Twin.Tree) :=
  ∀ {X X' Y Y' : Type} {I : Link X X'} {J : Link Y Y'} {p : Cmd K X Y} {q : Cmd K X' Y'},
    Program (shadow C) I J p q → tree p = a → ∀ {k : ℕ} {w : K}, w ≠ 0 → C.g.short k w →
      ∀ (x : X), Good C w k (I.repr x) → C.safe k a ((convert C I).repr x)

theorem Testable.zero (g : Testable C a) : Rated C (.seq a (.atom .test)) 0 := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    intro k b w hw hv hk x hx
    constructor
    · rw [Twin.tree,he.1,he.2]
      exact C.seq (g ha he.1 hw (C.g.mono hk hv) x (hx.mono hk)) (C.free rfl)
    · obtain ⟨_,he⟩ := he
      cases hb <;> simp only [Twin.tree,Twin.Tree.atom.injEq,reduceCtorEq] at he
      case atom he' =>
        cases he' <;> cases he
        exact good_bit

theorem Testable.seq (L : Laws C) (R : RunsPair C) (h : clean a) (g : Testable C d) :
    Testable C (.seq a d) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    intro k w hw hv x hx
    have hr := Rated.pure L R h ha he.1 hw hv (le_refl _) x hx
    apply C.seq (C.free (clean.linear h))
    rw [← he.1,R.out ha]
    exact g hb he.2 hw hv _ hr.2

theorem Testable.mul (L : Laws C) (R : RunsPair C) (h : clean a) :
    Testable C (.seq a (.atom .kmul)) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    obtain ⟨rfl,he⟩ := he
    cases hb <;> simp only [Twin.tree,Twin.Tree.atom.injEq,reduceCtorEq] at he
    case atom he' =>
      cases he' <;> cases he
      intro k w hw hv x hx
      have hr := Rated.pure L R h ha rfl hw hv (le_refl _) x hx
      apply C.seq hr.1
      rw [R.out ha,convert_pair,convert_base]
      apply C.multiply
      apply Or.inl
      have hh := hr.2.first
      simp only [shadow,Twin.base,Twin.includeScalar_self,good_field] at hh
      exact C.bound (P:=fun z => C.g.short k (w*z)) ⟨w,hw,hv,fun _ e => e⟩ hh

end WLMI.ThreadBits.Scanning
