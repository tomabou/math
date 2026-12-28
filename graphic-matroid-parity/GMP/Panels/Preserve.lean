import GMP.Panels.Erase

/-!
# Persistence of the numerical registry under realized pivots

Only the surviving columns and rows are compared. This allows the
same proof for immediate closure and for monotone permissions.
-/

namespace GMP.Panels.Board

open UMP.Root UMP.Root.UnitStep UMP.Profile

variable {R X : Type} {V W : Board X} {B C : Board R} {name : X → R}
  {u v : Front X} {E : Option X} {x y : X} {i j : R} {h d : ℕ}
  {g : Copies V B name} {p : B.Path h} {A : Advance p C} {f : Footprints g p u}

theorem away (B : Board R) (diff : B.level i ≠ B.level j + 1) : B.A i j = 0 :=
  Classical.byContradiction fun ne => diff (B.adjacent _ _ ne)

theorem Advance.column (A : Advance p C) (bound : d < h)
    (si : A.survives i) (sj : A.survives j) (level : C.level i = d+1) :
    C.A i j = (p.pivot d bound).update (B.A i) j := by
  by_cases atLevel : C.level j = d
  · exact A.action d bound _ _ si sj level atLevel
  have off : C.level i ≠ C.level j + 1 := by omega
  rw [C.away off]
  rw [A.levels] at level off
  have left := (p.level (d+1) bound).1.trans level.symm
  have right := (p.level (d+1) bound).2.trans level.symm
  have l : B.A (p.pair (d+1)).1 j = 0 := B.away (left ▸ off)
  have r : B.A (p.pair (d+1)).2 j = 0 := B.away (right ▸ off)
  simp [Pivot.update,Pivot.left,Pivot.right,Path.pivot,B.away off,l,r]

namespace Erasure

variable (r : Erasure A f v)
include r

theorem new_column (k : Restriction W C name) (bound : d < h)
    (hx : v.keep x = true) (level : W.level x = d+1) :
    Front.Image v name (W.A x) ((p.pivot d bound).update (B.A (name x))) := by
  intro y hy
  rw [k.table]
  exact A.column bound (r.available _ hx) (r.available _ hy) ((k.levels x).symm.trans level)

omit r in
theorem reflects (one : Function.Injective name) {z : X} (h : E.map name = some (name z)) :
    E = some z := by
  cases E with
  | none => contradiction
  | some x => exact congrArg some (one (Option.some.inj h))

theorem change (acc : V.Accurate u) (tied : g.Grouped u) (bound : d < h) :
    Change (p.pivot d bound) B.A (u.lift name) (v.lift name)
      ((f.fst d).map name) ((f.snd d).map name) := by
  have left := f.left d bound.le
  have right := f.right d bound.le
  have pos := p.possible d bound.le
  refine ⟨g.impact acc tied pos left,g.impact acc tied pos.swap right,?_,
    Front.lift_refines _ r.thin r.colors,?_,?_⟩
  · intro z l q
    cases e : f.fst d with
    | none => rw [e] at l; contradiction
    | some a =>
      rw [e,Option.map_some] at l
      cases l
      exact g.colors acc pos left right a e (reflects g.injective q)
  · intro i hi eq
    obtain ⟨a,rfl,keep⟩ := Front.lifted.mp hi
    rw [Front.lifted_tint g.injective] at eq
    exact (((r.kept a).mp keep).2.2 d bound.le).1 (reflects g.injective eq)
  · intro i hi eq
    obtain ⟨a,rfl,keep⟩ := Front.lifted.mp hi
    rw [Front.lifted_tint g.injective] at eq
    exact (((r.kept a).mp keep).2.2 d bound.le).2 (reflects g.injective eq)

omit r in
theorem levels (g : Copies V B name) (A : Advance p C) (k : Restriction W C name) : W.level = V.level := by
  funext z
  rw [k.levels,A.levels,g.levels]

theorem cert (acc : V.Accurate u) (tied : g.Grouped u) (k : Restriction W C name) :
    Certified W.A v v := by
  intro x y hx hy eq nx ny
  obtain ⟨a,ha,nz⟩ := nx
  have level := W.adjacent x a nz
  have bound : W.level a < h := level.ge.trans ((k.levels x).le.trans (A.height _))
  rw [r.colors] at eq
  have same : W.level y = W.level x := by rw [levels g A k,acc.level _ _ eq]
  have left := r.new_column k bound hx level
  have right := r.new_column k bound hy (same.trans level)
  have oldL : Front.Image u name (V.A x) (B.A (name x)) := fun z _ => g.table _ z
  have oldR : Front.Image u name (V.A y) (B.A (name y)) := fun z _ => g.table _ z
  have lx := left.hit.mp (show v.Hit (W.A x) from ⟨a,ha,nz⟩)
  have ry := right.hit.mp ny
  have edit := r.change acc tied bound
  have ox := oldL.hit.mpr (edit.origins (i := name x) lx)
  have oy := oldR.hit.mpr (edit.origins (i := name y) ry)
  have w := acc.cert x y (r.thin _ hx) (r.thin _ hy) eq ox oy
  have relation := (Front.Image.related g.injective oldL oldR ox).mp w
  exact (Front.Image.related g.injective left right (left.hit.mpr lx)).mpr
    (relation.pivot edit lx ry)

theorem accurate (acc : V.Accurate u) (tied : g.Grouped u) (k : Restriction W C name)
    (old : ∀ a b, W.forced a b → V.forced a b)
    (mate : ∀ a b, W.forced a b → ∀ i j, W.Reach i j →
      (i = a → u.tint j = u.tint b) ∧ (j = a → u.tint i = u.tint b)) :
    W.Accurate v := by
  refine ⟨?_,r.source acc k,r.live acc k,r.cert acc tied k,?_,?_⟩
  · intro a b eq
    rw [r.colors] at eq
    rw [levels g A k]
    exact acc.level _ _ eq
  · intro a b forced
    exact (acc.guards.one a b (old _ _ forced)).keep r.colors
  · rw [r.colors]
    exact mate

end Erasure
end GMP.Panels.Board
