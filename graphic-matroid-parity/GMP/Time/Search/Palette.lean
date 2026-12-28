import GMP.Time.Search.Height
import GMP.Time.Search.Owners
import GMP.Shell.Position

/-!
# One raw position of the frozen schedule
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI GMP.Shell

abbrev Physical := Size × Rows × Climb.Guide × Routes.Paths
abbrev Palette := Physical × Stage × Table

namespace Palette

abbrev n (a : Palette) := a.1.1.1
abbrev m (a : Palette) := a.1.1.2
abbrev rows (a : Palette) := a.1.2.1
abbrev guide (a : Palette) := a.1.2.2.1
abbrev paths (a : Palette) := a.1.2.2.2
abbrev round (a : Palette) := a.2.1.1.1
abbrev tags (a : Palette) := a.2.1.1.2.1
abbrev book (a : Palette) := a.2.1.1.2.2
abbrev jump (a : Palette) := a.2.1.2.1
abbrev cuts (a : Palette) := a.2.2

def traceAt (z : Palette × ℕ) : Run (ℕ × ℕ) :=
  let a := z.1
  let i := z.2
  Cost.bind (Cost.read a.cuts i Row.blank) fun d =>
  branch (Cost.eq d.tip 0)
    (fun _ => Cost.bind (Cost.read a.book.links i 0) fun f =>
      Cost.bind (Cost.read a.jump f (0,0)) fun p =>
      Cost.bind (Cost.read a.paths.2 i 0) fun g => ret (p.2,g))
    (fun _ => Cost.bind (Cost.read a.paths.2 d.tip 0) fun g => ret (i,g))

theorem trace_checked : Expr Bit traceAt := by certify_cost

def own (a : Palette) (i : ℕ) := owner a.cuts i (memo a.jump (a.book.link i))

def route (a : Palette) (i : ℕ) := Routes.Paths.ref a.paths.2 (through a.cuts i)

theorem trace_eq (a : Palette) (i : ℕ) :
    traceAt (a,i) = ((a.own i,a.route i),if (getRow a.cuts i).tip = 0 then 10 else 6) := by
  have read : Cost.read a.cuts i Row.blank = (getRow a.cuts i,1) := rfl
  by_cases hit : (getRow a.cuts i).tip = 0 <;>
    simp only [traceAt,read,Cost.bind,branch,Cost.eq,decide_eq_true_eq,own,route,owner,through,
      hit,ite_true,ite_false,ret] <;> rfl

def draw (z : Palette × ℕ) : Run (Palette × Shell.Position) :=
  let a := z.1
  let i := z.2
  branch (Cost.eq i 0) (fun _ => ret (a,Position.blank)) (fun _ =>
    Cost.bind (traceAt z) fun o =>
    Cost.bind (mark ((i,a.round,a.m),a.tags,a.guide)) fun t =>
    Cost.bind (side ((a.1.1,a.rows),i)) fun b =>
    Cost.bind (source ((a.1.1,a.rows),i)) fun r =>
    ret (a,t.1,o.1,b,t.2,r,o.2))

theorem draw_checked : Checked Bit draw := by
  certify_cost [trace_checked,mark_checked,side_checked,source_checked]

def painted (a : Palette) (i : ℕ) : Shell.Position :=
  if i=0 then Position.blank else
    (measure i a.round a.m a.tags a.guide,a.own i,part a.n a.m a.rows i,(Tags.get a.tags i).live,
      rootFlag a.n a.m a.rows i,a.route i)

theorem draw_eq (a : Palette) (i : ℕ) :
    (draw (a,i)).1 = (a,a.painted i) ∧ (draw (a,i)).2 ≤ 62 := by
  by_cases z : i=0
  · simp [draw,Cost.eq,branch,ret,z,painted]
  have tr := trace_eq a i
  obtain ⟨m,h⟩ := mark_eq i a.round a.m a.tags a.guide
  obtain ⟨s,r⟩ := side_eq a.n a.m a.rows i
  have pair : a.1.1 = (a.n,a.m) := rfl
  simp only [draw,painted,Cost.eq,branch,decide_eq_true_eq,z,ite_false,Cost.bind,ret,tr,m,
    pair,s,source_eq,true_and]
  split <;> omega

end Palette
end GMP.Search.Frozen
