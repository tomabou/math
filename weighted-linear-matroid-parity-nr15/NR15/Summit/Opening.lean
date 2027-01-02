import NR15.Summit.Complete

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

def first (t : Stage F) := w.finish t (w.fst t) 1
def grant (t : Stage F) (s : S) := w.credit t s / 16

theorem begins (t : Stage F) : Good a t (w.first t) ∧
    (∃ b l, Past t (a.read t (w.first t)) b l ∧
      w.grant t (w.first t) ≤ d.up t + d.price t b l) ∧
    w.fee t (w.fst t) 1 ≤ 700000*d.up t := by
  obtain ⟨v,k,x⟩ := w.initial t
  have z := t.bounds.2.1
  have f : a.ok t (w.first t) := w.end_ok v Nat.one_pos z
  obtain ⟨l,ds,m,q⟩ := w.settle v Nat.one_pos z
  rw [k] at m
  obtain ⟨clr,pre,r⟩ := m.clear_first
  obtain ⟨p,y⟩ := q _ r
  have b := d.total pre
  have e := w.hold _ _ f
  have u := w.fee_one v z (g:=1)
  have j := positive d t 1
  have i := d.room t
  unfold first at e
  refine ⟨⟨f,clr,_,_,pre⟩,⟨_,_,pre,?_⟩,?_⟩
  · unfold grant first
    linarith only [y,u,x,p,j,i]
  linarith only [e,y,x,b,i]

def go (t : Stage F) (s : S) := decide (w.cap t < (a.read t s).live.card)
def next (t : Stage F) (s : S) :=
  if w.go t s then w.finish t (w.move t s).2 (w.move t s).1 else s
def due (t : Stage F) (s : S) :=
  if w.go t s then 1 + (w.cost t s + w.fee t (w.move t s).2 (w.move t s).1)/16 else idle t

end Work
end NR15.Summit
