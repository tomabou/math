import NR15.Control.Schedule

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}
namespace Machine
variable (a : Machine F S X) {x : Loc F S}


def changed (t : Stage F) (s : S) (g : ℕ) :=
  (a.read t s).chosen ∆ (a.read t (a.ask t s g).2).chosen

inductive Chain (a : Machine F S X) (t : Stage F) : S → ℕ → S → List ℕ → List (Selection t.pairs) → ℝ → Prop where
  | last {s : S} {g : ℕ} (u : a.ok t s) (p : 0 < g) (q : g ≤ t.rows)
      (e : (a.ask t s g).1 < g ∨ t.rows ≤ 2*g) :
      a.Chain t s g (a.ask t s g).2 [g] [a.changed t s g] (a.bill t s g)
  | more {s y : S} {g : ℕ} {l : List ℕ} {ds : List (Selection t.pairs)} {c : ℝ}
      (u : a.ok t s) (p : 0 < g) (q : g ≤ t.rows)
      (e : (a.ask t s g).1 = g) (b : 2*g < t.rows)
      (tail : a.Chain t (a.ask t s g).2 (2*g) y l ds c) :
      a.Chain t s g y (g::l) (a.changed t s g :: ds) (a.bill t s g + c)

variable {a} {l : List ℕ} {ds : List (Selection t.pairs)} {c : ℝ}

theorem Chain.out (z : a.Chain t s g s' l ds c) :
    a.ok t s' ∧ (a.read t s').dual = (a.read t s).dual ∧
    Root.Rounds t.array.matrix t.charge (a.read t s).dual (a.read t s).chosen
      (a.read t s).live g (a.read t s').chosen (a.read t s').live l ds := by
  induction z with
  | last u p q e =>
    obtain ⟨x,y,v⟩ := a.move _ _ _ u p q
    exact ⟨x,y,.last v e⟩
  | more u p q e _ _ ih =>
    obtain ⟨_,y,v⟩ := a.move _ _ _ u p q
    obtain ⟨h,k,m⟩ := ih
    rw [e] at v
    rw [y] at m
    exact ⟨h,k.trans y,.more v m⟩

theorem Chain.reserve (z : a.Chain t s g s' l ds c) {w : S → ℝ} {f : ℕ → ℝ} {p : ℝ}
    (cost : ∀ x j, a.ok t x → 0 < j → j ≤ t.rows →
      a.bill t x j + w (a.ask t x j).2 ≤ w x + f j + p*(a.changed t x j).card) :
    c + w s' ≤ w s + (l.map f).sum + p*lengths ds := by
  induction z with
  | @last s g u y v _ =>
    change _ ≤ _ + (f g+0) + p*((↑((a.changed t s g).card+0:ℕ)):ℝ)
    simpa using cost s g u y v
  | @more s y g l ds c u v k _ _ _ ih =>
    change _ ≤ _ + (f g + (l.map f).sum) + p*((↑((a.changed t s g).card+lengths ds:ℕ)):ℝ)
    push_cast
    linarith only [ih,cost s g u v k]

end Machine
end NR15.Control
