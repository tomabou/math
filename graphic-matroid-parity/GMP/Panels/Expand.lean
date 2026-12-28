import GMP.Panels.Linear

/-!
# Simultaneous expansion of an arbitrary pair of realized witnesses

The current determinant and the determinant one level lower use
opposite sides of a copy. Only one depends on its exit. Replacing
one witness at a time therefore preserves both determinants.
-/

namespace GMP.Panels.Board.Copies

open UMP.Root Finset

variable {R X : Type} {V : Board X} {B : Board R} {name : X → R}
  (g : Copies V B name) {i j a b : R} {x y : X} {xs : List (R × R)}

include g

theorem any (r : B.Route a b xs) (mem : x ∈ g.siblings a)
    (eq : B.A (name x) = B.A a) : B.Route (name x) b xs := by
  cases r with
  | leaf l r hi hj diff =>
    rw [(g.roots a l hi).2 _ mem]
    exact .leaf l r hi hj diff
  | up c tail => exact .up (by rw [eq]; exact c) tail

theorem pick (r : B.Route a b xs) :
    ∃ x ∈ g.siblings a, B.Route (name x) b xs := by
  cases r with
  | leaf l r hi hj diff =>
    obtain ⟨⟨x,hx⟩,origin⟩ := g.roots a l hi
    exact ⟨x,hx,by rw [origin _ hx]; exact .leaf l r hi hj diff⟩
  | up c tail =>
    rcases g.linear a with ⟨avail,low⟩|high
    · obtain ⟨x,hx⟩ := avail
      exact ⟨x,hx,g.any (.up c tail) hx (low.1 _ hx)⟩
    · obtain ⟨x,hx,contact⟩ := Cross.columns c high.2
      exact ⟨x,hx,.up contact tail⟩

theorem row (step : Cross (B.A i) (B.A j) a b) (r : B.Route a b xs) :
    ∃ x ∈ g.siblings a,
      Cross (B.A i) (B.A j) (name x) b ∧ B.Route (name x) b xs := by
  rcases g.linear a with ⟨avail,low⟩|high
  · obtain ⟨x,hx,contact⟩ := Cross.rows step low.2
    exact ⟨x,hx,contact,g.any r hx (low.1 _ hx)⟩
  obtain ⟨x,hx,tail⟩ := g.pick r
  refine ⟨x,hx,?_,tail⟩
  simpa only [Cross,high.1 x hx] using step

theorem pair (step : Cross (B.A i) (B.A j) a b) (r : B.Route a b xs) :
    ∃ x y, Cross (B.A i) (B.A j) (name x) (name y) ∧ B.Route (name x) (name y) xs := by
  obtain ⟨x,_,left,old⟩ := g.row step r
  obtain ⟨y,_,right,new⟩ := g.row left.flip old.reverse
  exact ⟨x,y,right.flip,new.reverse⟩

theorem reduce (r : B.Route (name x) (name y) xs) : V.Possible x y := by
  induction xs generalizing x y with
  | nil =>
    cases r with
    | leaf l t hx hy ne =>
      exact ⟨_,.leaf ((g.levels _).trans l) ((g.levels _).trans t)
        ((g.source _).trans hx) ((g.source _).trans hy) (fun e => ne (congrArg _ e))⟩
  | cons p xs ih =>
    cases r with
    | up c tail =>
      obtain ⟨u,v,contact,old⟩ := g.pair c tail
      exact (ih old).up (g.toRestriction.cross.mpr contact)

theorem equivalent : V.Possible x y ↔ B.Possible (name x) (name y) :=
  ⟨g.toRestriction.possible,fun ⟨_,r⟩ => g.reduce r⟩

theorem isolate (r : B.Possible a (name y)) :
    ∃ x ∈ g.siblings a, V.Possible x y := by
  obtain ⟨_,t⟩ := r
  obtain ⟨x,hx,old⟩ := g.pick t
  exact ⟨x,hx,g.reduce old⟩

theorem neighbors (r : B.Possible a b) :
    ∃ x ∈ g.siblings a, ∃ y ∈ g.siblings b, V.Possible x y := by
  obtain ⟨_,t⟩ := r
  obtain ⟨x,hx,old⟩ := g.pick t
  obtain ⟨y,hy,new⟩ := g.pick old.reverse
  exact ⟨x,hx,y,hy,g.reduce new.reverse⟩

end GMP.Panels.Board.Copies
