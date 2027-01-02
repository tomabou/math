import NR15.Summit.Visit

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

def Trims (t : Stage F) (u v : t.Snapshot) :=
  ∃ ρ, u.dual.Respects u.live ρ ∧ (u.dual.fold ρ).Simple u.live ∧
    v = reduced u.chosen u.live (u.dual.fold ρ)

theorem Trims.visit (w : a.Chain t s g x l ds σ) (q : Trims t (a.read t x) v) :
    Visit t (a.read t s) g v l ds := by
  obtain ⟨_,y,e⟩ := w.out
  obtain ⟨ρ,h,p,rfl⟩ := q
  rw [y] at h p ⊢
  exact ⟨e,ρ,h,p,rfl⟩

def Good (a : Machine F S X) (t : Stage F) (s : S) :=
  a.ok t s ∧ Clear t (a.read t s) ∧ ∃ b l, Past t (a.read t s) b l

structure Work (a : Machine F S X) (d : Plan) where
  limit : ℕ
  same : ∀ t, a.limit t = t.limit limit
  fst : Stage F → S
  credit : Stage F → S → ℝ
  trim : Stage F → S → S
  cap : Stage F → ℕ
  move : Stage F → S → ℕ × S
  cost : Stage F → S → ℝ
  initial : ∀ t, a.ok t (fst t) ∧ a.read t (fst t) = t.first ∧ credit t (fst t) ≤ d.up t
  hold : ∀ t s, a.ok t s → 0 ≤ credit t s
  ask : ∀ t s j, a.ok t s → 0 < j → j ≤ t.rows →
    a.bill t s j + credit t (a.ask t s j).2 ≤
      credit t s + d.call t j + d.flip t*(a.changed t s j).card
  tidy : ∀ t s, a.ok t s →
    a.ok t (trim t s) ∧ Trims t (a.read t s) (a.read t (trim t s)) ∧
      credit t (trim t s) ≤ credit t s + d.call t 1
  advance : ∀ t s, Good a t s → cap t < (a.read t s).live.card →
    let z := move t s
    a.ok t z.2 ∧ Shift t (a.read t s) (a.read t z.2) z.1 ∧
      1 ≤ cost t s ∧ cost t s + credit t z.2 ≤ credit t s + d.call t z.1


end NR15.Summit
