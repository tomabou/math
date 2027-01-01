import WLMI.ThreadBits.SurveySound

/-! # One layer of pairwise field products with a common denominator -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


def square (C : Machine K) (b : ℕ) := (b+1)+(b+1)+C.g.loss

def Quad (C : Machine K) (a : Twin.Tree) :=
  ∀ {X X' Y Y' : Type} {I : Link X X'} {J : Link Y Y'} {p : Cmd K X Y} {q : Cmd K X' Y'},
    Program (shadow C) I J p q → tree p = a → ∀ {b : ℕ} {w : K},
      w ≠ 0 → C.g.short b w → ∀ (x : X), Good C w b (I.repr x) →
      C.safe (b+1) (tree p) ((convert C I).repr x) ∧
        Good C (w*w) (square C b) (J.repr (p.run x).1)

theorem Quad.free (L : Laws C) (R : RunsPair C) (h : clean a) : Quad C a := by
  intro X X' Y Y' I J p q hp he b w hw hv x hx
  have H := Rated.pure L R h hp he hw hv (by omega : b+0 ≤ b+1) x hx
  refine ⟨H.1,?_⟩
  intro z hz
  rw [mul_assoc]
  exact C.g.mono (by unfold square; omega) (C.g.times hv (H.2 _ hz))

theorem Quad.mul (L : Laws C) (R : RunsPair C) (h : Easy a 1) :
    Quad C (.seq a (.atom .kmul)) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    obtain ⟨rfl,he⟩ := he
    cases hb <;> simp only [Twin.tree,Twin.Tree.atom.injEq,reduceCtorEq] at he
    case atom he' =>
      cases he' <;> cases he
      intro b w hw hv x hx
      have hr := h.sound L R ha rfl hw hv le_rfl x hx
      have hh := hr.2
      simp only [shadow,Twin.pair,Twin.base,Twin.includeScalar_self,good_prod,good_field] at hh
      constructor
      · apply C.seq hr.1
        rw [R.out ha,convert_pair,convert_base]
        apply C.multiply
        apply Or.inl
        exact C.bound (P:=fun z => C.g.short (b+1) (w*z))
          ⟨w,hw,C.g.mono (by omega) hv,fun _ e => e⟩ hh.1
      · simp only [Cmd.run,addCost,shadow,Twin.base,Twin.includeScalar_self,good_field]
        rw [mul_mul_mul_comm]
        exact C.g.times hh.1 hh.2

theorem Quad.pair (h : Quad C a) (g : Quad C d) : Quad C (.pair a d) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.pair.injEq,reduceCtorEq] at he
  case pair ha hb =>
    intro b w hw hv x hx
    have s := h ha he.1 hw hv x hx
    have t := g hb he.2 hw hv x hx
    refine ⟨C.pair s.1 t.1,?_⟩
    rw [Cmd.run]
    exact s.2.pair t.2

theorem Quad.table (h : Quad C a) : Quad C (.table n a) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.table.injEq,reduceCtorEq] at he
  case table ha =>
    obtain ⟨rfl,he⟩ := he
    intro b w hw hv x hx
    have H := fun i : Fin _ => h ha he hw hv (x,i) (hx.pair good_nat)
    refine ⟨C.table (fun i => (H i).1),?_⟩
    rw [Cmd.run]
    exact good_array.mpr (fun i => (H i).2)

end WLMI.ThreadBits.Scanning
