import WLMI.ThreadBits.SurveyJet

/-! # Independent scalar checks after an additive prefix -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


def Ends (C : Machine K) (a : Twin.Tree) (t : ℕ) :=
  ∀ {X X' Y Y' : Type} {I : Link X X'} {J : Link Y Y'} {p : Cmd K X Y} {q : Cmd K X' Y'},
    Program (shadow C) I J p q → tree p = a → ∀ {k b : ℕ} {w : K},
      w ≠ 0 → C.g.short b w → b+t ≤ k → ∀ (x : X),
      Good C w b (I.repr x) → C.safe k a ((convert C I).repr x)

theorem Ends.last (h : ∀ k, t ≤ k → ∀ x, C.safe k a x) : Ends C a t :=
  by intro X X' Y Y' I J p q _ _ k b w _ _ hkb x _; exact h k (by omega) _

theorem Ends.seq (L : Laws C) (R : RunsPair C) (h : Easy a n) (g : Ends C d m) :
    Ends C (.seq a d) (n+m) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    intro k b w hw hv hk x hx
    obtain ⟨s,v⟩ := h.sound L R ha he.1 hw hv (by omega : b+n ≤ k) x hx
    rw [← he.1]
    apply C.seq s
    rw [R.out ha]
    exact g hb he.2 hw (C.g.mono (by omega : b ≤ b+n) hv) (by omega) _ v

theorem Ends.jet {A : Link X X} {B : Link Y Y} {P : LV.Jet K X Y}
    (h : Ends C (tree P.body) t) (hp : Twin.Joint (shadow C) A B P P)
    {w : K} (hw : w ≠ 0) (hv : C.g.short b w) {x : X} (hx : Good C w b (A.repr x)) :
    JTrace C (b+t) P ((convert C A).repr x) := by
  intro ξ
  obtain ⟨u,hu⟩ := Setup.loaded hp.tape ξ
  obtain ⟨g,v⟩ := good_tape (C:=C) (k:=b) hp.tape w u
  rw [hu,← v]
  exact h hp.body rfl hw hv le_rfl (x,u) (hx.pair g)

end WLMI.ThreadBits.Scanning
