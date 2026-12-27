import WLMI.ThreadBits.SurveyJet

/-! # Height over two typed prefix commands and an arbitrary final projection -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open Twin (tree Link Program)
open WLMI.Model
variable {K X Y Z X' Y' Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'}
  {p : Cmd K X Y} {q : Cmd K Y Z} {p' : Cmd K X' Y'} {q' : Cmd K Y' Z'}

theorem firstTwo (L : Laws C) (R : RunsPair C) (hp : Program (shadow C) I J p p')
    (hq : Program (shadow C) J H q q') (ha : Easy (tree p) n) (hd : Easy d m)
    (he : tree q = .seq d e) (hs : ∀ z, C.safe k e z)
    {w : K} (hw : w ≠ 0) (hv : C.g.short b w) (hk : b+n+m ≤ k)
    {x : X} (hx : Good C w b (I.repr x)) :
    C.safe k (tree (.seq p q)) ((convert C I).repr x) := by
  obtain ⟨s,v⟩ := ha.sound L R hp rfl hw hv (by omega : b+n ≤ k) x hx
  apply C.seq s
  rw [R.out hp]
  cases hq <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq h₁ h₂ =>
    have hz := hd.sound L R h₁ he.1 hw (C.g.mono (Nat.le_add_right _ _) hv) hk _ v
    exact C.seq hz.1 (by rw [he.2]; exact hs _)

end WLMI.ThreadBits.Scanning
end
