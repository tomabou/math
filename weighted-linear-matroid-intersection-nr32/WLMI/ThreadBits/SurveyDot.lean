import WLMI.ThreadBits.SurveyProbe

/-! # The sum accumulator is never fed to the multiplication -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


private def extract : Twin.Tree := .pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))

private theorem applying (L : Laws C) (R : RunsPair C) (h : Testable C a)
    {W : Link U U'} {s : Cmd K (X × Fin n × Y) U} {s' : Cmd K (X' × Fin n × Y') U'}
    (hp : Program (shadow C) (Twin.pair I (Twin.pair (Twin.same (A:=Fin n)) J)) W s s')
    (hs : tree s = .seq extract a) {w : K} (hw : w ≠ 0) (hv : C.g.short k w)
    (x : X) (hx : Good C w k (I.repr x)) (i : Fin n) (y : Y) (hy : Good C w k (J.repr y)) :
    C.safe k a (.prod ((convert C I).repr x) (.nat i.val)) := by
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at hs
  case seq hu hz =>
    have pre := Rated.pure L R (show clean extract from rfl) hu hs.1 hw hv (le_refl _)
      (x,i,y) (hx.pair (good_nat.pair hy))
    have hh := h hz hs.2 hw hv _ pre.2
    rw [← R.out hu,hs.1] at hh
    simp only [extract,C.out_pair,C.out_seq,C.out_snd,C.out_fst] at hh
    exact hh

theorem Testable.probe (L : Laws C) (R : RunsPair C) (ha : clean a) (hd : clean d) :
    Testable C (Scanning.probe n a d) := by
  intro X X' Y Y' I J p q hp he
  unfold Scanning.probe at he
  cases hp <;> simp only [Twin.tree,Twin.Tree.fold.injEq,reduceCtorEq] at he
  case fold hz hs =>
    intro k w hw hv x hx
    obtain ⟨rfl,he,hs'⟩ := he
    have z := Rated.pure L R (show clean (.atom .kzero) from rfl) hz he hw hv (le_refl _) x hx
    apply C.sigma
    intro i
    cases hs <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at hs'
    case seq hp _ =>
      obtain ⟨he,_⟩ := hs'
      cases hp <;> simp only [Twin.tree,Twin.Tree.pair.injEq,reduceCtorEq] at he
      case pair h rest trailing =>
        exact applying L R (Testable.mul L R (clean.pair ha hd)) h he.1 hw hv x hx i _ z.2

end WLMI.ThreadBits.Scanning
