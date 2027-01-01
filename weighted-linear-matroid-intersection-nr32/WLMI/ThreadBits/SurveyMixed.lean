import WLMI.ThreadBits.SurveyQuad

/-! # Projecting, concatenating, and storing a layer of pairwise products -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


theorem Quad.after (L : Laws C) (R : RunsPair C) (h : clean a) (g : Quad C d) :
    Quad C (.seq a d) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    intro b w hw hv x hx
    have s := Rated.pure L R h ha he.1 hw hv (by omega : b+0 ≤ b+1) x hx
    have t := g hb he.2 hw hv _ s.2
    constructor
    · apply C.seq s.1
      rw [R.out ha]
      exact t.1
    · rw [Cmd.run]; exact t.2

theorem square_scale {w : K} (hv : C.g.short b w) : C.g.short (square C b) (w*w) :=
  C.g.mono (by unfold square; omega) (C.g.times hv hv)

theorem Quad.before (L : Laws C) (R : RunsPair C) (h : Quad C a) (g : clean d) :
    Quad C (.seq a d) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    intro b w hw hv x hx
    have s := h ha he.1 hw hv x hx
    refine ⟨C.seq s.1 (C.free (clean.linear (he.2.symm ▸ g))),?_⟩
    rw [Cmd.run]
    exact (Rated.pure L R g hb he.2 (mul_ne_zero hw hw) (square_scale hv) le_rfl _ s.2).2

theorem Quad.join (L : Laws C) (R : RunsPair C) (h : Quad C a) (g : Quad C d)
    (c : clean e) : Quad C (.seq (.pair a d) e) :=
  Quad.before L R (Quad.pair h g) c

theorem Quad.value (h : Quad C (tree p)) (hp : Program (shadow C) I J p q)
    {w : K} (hw : w ≠ 0) (hv : C.g.short b w) {x : X} (hx : Good C w b (I.repr x)) :
    C.safe (b+1) (tree p) ((convert C I).repr x) ∧
      Good C (w*w) (square C b) (J.repr (p.run x).1) := h hp rfl hw hv x hx

end WLMI.ThreadBits.Scanning
