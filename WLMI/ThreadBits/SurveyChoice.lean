import WLMI.ThreadBits.SurveyTyped

/-! # Conditional paths of a bounded search -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


theorem Rated.branch (h : Rated C a n) (g : Rated C d m) (u : Rated C e l) :
    Rated C (.branch a d e) (max n (max m l)) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.branch.injEq,reduceCtorEq] at he
  case branch ha hb hc =>
    intro k b w hw hv hk x hx
    have sa := h ha he.1 hw hv (by omega : b+n ≤ k) x hx
    have sb := g hb he.2.1 hw hv (by omega : b+m ≤ k) x hx
    have sc := u hc he.2.2 hw hv (by omega : b+l ≤ k) x hx
    refine ⟨C.branch sa.1 sb.1 sc.1,?_⟩
    rw [Cmd.run]
    dsimp only [addCost]
    split
    · exact sb.2.mono (by omega)
    · exact sc.2.mono (by omega)

theorem Rated.option (L : Laws C) (R : RunsPair C)
    (h : Rated C a n) (g : Rated C d m) (u : Rated C e l) :
    Rated C (.option a d e) (n+max m l) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.option.injEq,reduceCtorEq] at he
  case option ha hb hc =>
    intro k b w hw hv hk x hx
    have sa := h ha he.1 hw hv (by omega : b+n ≤ k) x hx
    have sb := g hb he.2.1 hw hv (by omega : b+m ≤ k) x hx
    have oa := R.out ha x
    rw [convert_opt] at oa
    have hsa := sa.2
    rw [Cmd.run]
    dsimp only [addCost]
    split
    · rename_i he
      rw [he] at oa
      refine ⟨L.option sa.1 (fun _ => sb.1) ?_,sb.2.mono (by omega)⟩
      intro y hy; rw [oa] at hy; contradiction
    · rename_i v hev
      rw [hev] at oa hsa
      have hy := good_some.mp hsa
      have sc := u hc he.2.2 hw (C.g.mono (Nat.le_add_right b n) hv) (by omega : b+n+l ≤ k)
        (x,v) ((hx.mono (Nat.le_add_right b n)).pair hy)
      refine ⟨L.option sa.1 (fun _ => sb.1) ?_,sc.2.mono (by omega)⟩
      intro y hy
      rw [oa] at hy
      cases hy
      exact sc.1

theorem Rated.sum (L : Laws C) (R : RunsPair C)
    (h : Rated C a n) (g : Rated C d m) (u : Rated C e l) :
    Rated C (.sum a d e) (n+max m l) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.sum.injEq,reduceCtorEq] at he
  case sum ha hb hc =>
    intro k b w hw hv hk x hx
    have sa := h ha he.1 hw hv (by omega : b+n ≤ k) x hx
    have oa := R.out ha x
    rw [convert_sum] at oa
    have hsa := sa.2
    rw [Cmd.run]
    dsimp only [addCost]
    split
    · rename_i v hev
      rw [hev] at oa hsa
      have sb := g hb he.2.1 hw (C.g.mono (Nat.le_add_right b n) hv) (by omega : b+n+m ≤ k)
        (x,v) ((hx.mono (Nat.le_add_right b n)).pair (good_left.mp hsa))
      refine ⟨L.sum sa.1 ?_ ?_,sb.2.mono (by omega)⟩
      · intro y hy; rw [oa] at hy; cases hy; exact sb.1
      · intro y hy; rw [oa] at hy; contradiction
    · rename_i v hev
      rw [hev] at oa hsa
      have sc := u hc he.2.2 hw (C.g.mono (Nat.le_add_right b n) hv) (by omega : b+n+l ≤ k)
        (x,v) ((hx.mono (Nat.le_add_right b n)).pair (good_right.mp hsa))
      refine ⟨L.sum sa.1 ?_ ?_,sc.2.mono (by omega)⟩
      · intro y hy; rw [oa] at hy; contradiction
      · intro y hy; rw [oa] at hy; cases hy; exact sc.1

end WLMI.ThreadBits.Scanning
