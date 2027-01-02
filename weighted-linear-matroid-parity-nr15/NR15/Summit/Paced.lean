import NR15.Summit.Forward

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

def pack (_ : Work a d) (t : Stage F) (s : S) := (t.rows,a.code t s)
def args (w : Work a d) (t : Stage F) (s : S) (g : ℕ) := (w.pack t s,g)

structure Wired (w : Work a d) : Prop where
  enter : Paced F Stage.input (fun t => w.args t (w.fst t) 1)
    d.up (fun t => a.limit t)
  trim : ∀ {I : Type} (u : I → Stage F) (p : I → S), (∀ i, a.ok (u i) (p i)) →
    Paced F (fun i => w.pack (u i) (p i))
      (fun i => w.pack (u i) (w.trim (u i) (p i))) (fun i => d.call (u i) 1) (fun i => a.limit (u i))
  test : ∀ {I : Type} (u : I → Stage F) (p : I → S), (∀ i, Good a (u i) (p i)) →
    Paced F (fun i => w.pack (u i) (p i)) (fun i => w.go (u i) (p i))
      (fun i => idle (u i)) (fun i => a.limit (u i))
  shift : ∀ {I : Type} (u : I → Stage F) (p : I → S), (∀ i, Good a (u i) (p i)) →
    (∀ i, w.go (u i) (p i) = true) →
    Paced F (fun i => w.pack (u i) (p i))
      (fun i => let z := w.move (u i) (p i); w.args (u i) z.2 z.1)
      (fun i => w.cost (u i) (p i)) (fun i => a.limit (u i))

variable {w}
theorem Wired.paid_finish (r : Wired w) {G : I → ℕ} (v : ∀ i, a.ok (U i) (J i))
    (h : ∀ i, 0 < G i) (q : ∀ i, G i ≤ (U i).rows) :
    Paced F (fun i => w.args (U i) (J i) (G i))
      (fun i => w.pack (U i) (w.finish (U i) (J i) (G i)))
      (fun i => w.fee (U i) (J i) (G i)) (fun i => a.limit (U i)) := by
  have y (i : I) : a.ok (U i) (a.sweep (U i) (J i) (G i)) := by
    obtain ⟨_,_,_,p,_⟩ := a.result (v i) (h i) (q i)
    exact p.out.1
  have z := (a.paid_sweep v h q).mono (U:=fun i => w.fee (U i) (J i) (G i))
    (fun i => le_add_of_nonneg_left (positive ..))
  have m := r.trim U _ y
  have p := Paced.input (F:=F) (a:=fun i => w.args (U i) (J i) (G i))
    (T:=fun i => w.fee (U i) (J i) (G i)) (Q:=fun i => a.limit (U i))
  exact (p.fst.fst.pair ((p.fst.fst.pair (p.fst.snd.pair p.snd)).seq z)).seq
    (m.mono (fun i => le_add_of_nonneg_right (by
      linarith only [a.covers (v i) (q i),Nat.cast_nonneg (α:=ℝ) (U i).rows])))

end Work
end NR15.Summit
