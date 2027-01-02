import NR15.Root.HiTaper
import NR15.Summit.Common

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical
namespace Sparse
open NR15.Digit NR15.Summit NR15.Control
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}

variable {G : Locations t.rows t.a.2.2.2.1 n} {w f : Fin n → ℕ}

theorem exceptional
    (ok : G.Fits u.dual) (paths : G.Paths u.dual)
    (red : (G.nodes u.live).Reduced u.live.card) (num : u.dual.live.card+1 = n)
    (ord : ¬Root.Sites.common (G.nodes u.live) u.live.card)
    (small : 64*(∑ i, w i) ≤ u.live.card*h)
    (lim : G.Maxima t.array.matrix (markedCost t.charge u.chosen) u.dual u.chosen u.live f)
    (chosen : z.chosen = u.chosen) (live : z.live = u.live)
    (mov : z.dual = G.move u.dual (G.width u.live (taper f w h))) :
    Shift t u z t.rows := by
  refine ⟨t.bounds.2.1,le_rfl,?_⟩
  rintro v c l m ds d a ⟨e,ρ,q,y,r⟩
  have valid : Feasible t.array.matrix (markedCost t.charge z.chosen) z.dual z.chosen z.live := by
    rw [chosen,live,mov]
    exact (lim.apply (u:=taper f w h) ok d.2.ready.valid (fun k hk => down ..)).2
  obtain ⟨rfl,p,k,e⟩ := whole (t:=t) (v:=v) valid e
  rw [chosen,live] at e
  rw [chosen] at p
  obtain ⟨g,x,_⟩ := sparse_step (d.past a) d.2 ok paths red num ord small lim mov e q y
  exact ⟨Clear.of_eq r x,_,(congrArg (fun b => Past t b _ _) r).mpr g,Nat.succ_pos _,p.symm⟩



end Sparse
end NR15.Root.High
