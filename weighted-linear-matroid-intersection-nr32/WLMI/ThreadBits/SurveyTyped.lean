import WLMI.ThreadBits.SurveyMachine
import WLMI.ThreadBits.SurveyLeaves

/-! # Typed data paths for the structural calculus -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


def On (C : Machine K) (I : Link X X') (J : Link Y Y') (p : Cmd K X Y) (t : ℕ) :=
  ∀ {k b : ℕ} {w : K}, w ≠ 0 → C.g.short b w → b+t ≤ k → ∀ (x : X),
    Good C w b (I.repr x) → C.safe k (tree p) ((convert C I).repr x) ∧
      Good C w (b+t) (J.repr (p.run x).1)

def Rated (C : Machine K) (a : Twin.Tree) (t : ℕ) :=
  ∀ {X X' Y Y' : Type} {I : Link X X'} {J : Link Y Y'} {p : Cmd K X Y} {q : Cmd K X' Y'},
    Program (shadow C) I J p q → tree p = a → On C I J p t

theorem Rated.mono (h : Rated C a n) (hn : n ≤ t) : Rated C a t := by
  intro X X' Y Y' I J p q hp he k b w hw hv hk x hx
  have H := h hp he hw hv (by omega : b+n ≤ k) x hx
  exact ⟨H.1,H.2.mono (by omega)⟩

theorem Rated.seq (R : RunsPair C) (h : Rated C a n) (g : Rated C d m) : Rated C (.seq a d) (n+m) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.seq.injEq,reduceCtorEq] at he
  case seq ha hb =>
    intro k b w hw hv hk x hx
    obtain ⟨s,v⟩ := h ha he.1 hw hv (by omega : b+n ≤ k) x hx
    obtain ⟨t,u⟩ := g hb he.2 hw (C.g.mono (by omega : b ≤ b+n) hv)
      (by omega : b+n+m ≤ k) _ v
    constructor
    · apply C.seq s
      rw [R.out ha]
      exact t
    · rw [Cmd.run,← Nat.add_assoc]; exact u

theorem Rated.pair (h : Rated C a n) (g : Rated C d m) : Rated C (.pair a d) (max n m) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.pair.injEq,reduceCtorEq] at he
  case pair ha hb =>
    intro k b w hw hv hk x hx
    obtain ⟨s,v⟩ := h ha he.1 hw hv (by omega : b+n ≤ k) x hx
    obtain ⟨t,u⟩ := g hb he.2 hw hv (by omega : b+m ≤ k) x hx
    refine ⟨C.pair s t,?_⟩
    rw [Cmd.run]
    exact (v.mono (by omega : b+n ≤ b+max n m)).pair (u.mono (by omega))

theorem Rated.table (h : Rated C a m) : Rated C (.table n a) m := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.table.injEq,reduceCtorEq] at he
  case table ha =>
    obtain ⟨rfl,he⟩ := he
    intro k b w hw hv hk x hx
    have H := fun i : Fin _ => h ha he hw hv hk (x,i) (hx.pair good_nat)
    refine ⟨C.table (fun i => (H i).1),?_⟩
    rw [Cmd.run]
    exact good_array.mpr (fun i => (H i).2)

end WLMI.ThreadBits.Scanning
