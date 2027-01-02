import NR15.Summit.Floor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : Machine F S X} {d : Plan}
namespace Work
variable (w : Work a d)

def finish (t : Stage F) (s : S) (g : ℕ) := w.trim t (a.sweep t s g)
def fee (_ : Work a d) (t : Stage F) (s : S) (g : ℕ) :=
  d.call t 1 + a.tally t s g

theorem fee_one (p : a.ok t s) (q : g ≤ t.rows) : 1 ≤ w.fee t s g := by
  unfold fee
  linarith only [a.covers p q,positive d t 1,Nat.cast_nonneg (α:=ℝ) t.rows]

theorem end_ok (p : a.ok t s) (h : 0 < g) (q : g ≤ t.rows) : a.ok t (w.finish t s g) := by
  obtain ⟨l,ds,b,c,_⟩ := a.result p h q
  exact (w.tidy t _ c.out.1).1

theorem settle (p : a.ok t s) (h : 0 < g) (q : g ≤ t.rows) :
    ∃ l ds, Visit t (a.read t s) g (a.read t (w.finish t s g)) l ds ∧
       ∀ b : Counts, b.added+b.removed = lengths ds →
         d.call t g ≤ d.price t b l ∧
         w.fee t s g + w.credit t (w.finish t s g) ≤ w.credit t s + 5*d.price t b l := by
  obtain ⟨l,ds,b,c,e⟩ := a.result p h q
  have x := a.sweep t s g
  obtain ⟨_,q,r⟩ := w.tidy t (a.sweep t s g) c.out.1
  refine ⟨l,ds,q.visit c,fun b n => ⟨min_price d b c,?_⟩⟩
  have k := c.reserve (w:=w.credit t) (f:=d.call t) (p:=d.flip t) (w.ask t)
  rw [← n,Nat.cast_add] at k
  have z := min_price d b c
  have y := first_charge d t h
  obtain ⟨e₁,e₂⟩ := each_row d t
  unfold finish fee
  unfold Plan.price at z ⊢
  linarith only [k,r,e,z,y,e₁,e₂]

end Work
end NR15.Summit
