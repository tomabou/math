import NR15.Summit.Visit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}

variable {G : Locations t.rows t.a.2.2.2.1 n} {w f : Fin n → ℕ}

theorem Clear.past (d : Clear t u) (p : Past t u c l) :
    Past t (reduced u.chosen u.live u.dual) c l :=
  (congrArg (fun x => Past t x c l) d.1).mp p

theorem Clear.of_eq {D : Prices t.rows t.a.2.2.2.1}
    (q : u = reduced u.chosen u.live D) (d : Root.Clean t.array.matrix t.charge D u.chosen u.live) :
    Clear t u := by
  have y : u.dual = D := congrArg Snapshot.dual q
  exact ⟨by rw [y];exact q,by rw [y];exact d⟩

theorem regular (big : Real.sqrt (t.rows:ℝ) ≤ u.live.card)
    (ok : G.Fits u.dual) (paths : G.Paths u.dual)
    (ord : Root.Sites.common (G.nodes u.live) u.live.card)
    (chosen : z.chosen = u.chosen) (live : z.live = u.live)
    (mov : z.dual = G.move u.dual (Root.Sites.width G u.live w h (fun _ => 1))) :
    Shift t u z 1 := by
  refine ⟨by decide,t.bounds.2.1,?_⟩
  rintro v c l m ds d a ⟨e,ρ,q,y,r⟩
  rw [chosen,live] at e
  obtain ⟨g,x,k⟩ := Root.Sites.common_step (d.past a) big d.2 ok paths ord mov e q y
  refine ⟨Clear.of_eq r x,_,?_,?_,k⟩
  · exact (congrArg (fun b => Past t b _ _) r).mpr g
  · change 0 < u.live.card+0
    have p : (0:ℝ) < ↑u.live.card := lt_of_lt_of_le
      (Real.sqrt_pos.mpr (by exact_mod_cast t.bounds.2.1)) big
    simpa using p


end NR15.Summit
