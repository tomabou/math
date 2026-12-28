import GMP.Panels.Mark

/-!
# The effect of erasing the consumed colors and the unavailable copies

A common numerical color can only be consumed at its own level. The
remaining queryable pairs are projected from the larger Schur table.
-/

namespace GMP.Panels.Board

open UMP.Root UMP.Root.UnitStep UMP.Profile

variable {R X : Type} {V W : Board X} {B C : Board R} {name : X → R}
  {u v : Front X} {E : Option X} {x y : X} {i j : R} {h d : ℕ}
  {g : Copies V B name} {p : B.Path h}

theorem Copies.mark_level (acc : V.Accurate u) (r : B.Possible i j)
    (tag : Mark u (g.siblings i) E) (eq : E = some (u.tint x)) : V.level x = B.level i := by
  obtain ⟨xs,t⟩ := r
  obtain ⟨a,ha,alt⟩ := g.pick t
  obtain ⟨_,_,_,old⟩ := g.isolate ⟨_,alt.reverse⟩
  have k := acc.live _ _ _ old.reverse
  rw [← acc.level a x (tag.unique eq a ha k),g.levels,alt.length.1,t.length.1]

/-- The two impacts are determined independently at each depth. -/
structure Footprints (g : Copies V B name) (p : B.Path h) (u : Front X) where
  fst : ℕ → Option X
  snd : ℕ → Option X
  left : ∀ d, d ≤ h → Mark u (g.siblings (p.pair d).1) (fst d)
  right : ∀ d, d ≤ h → Mark u (g.siblings (p.pair d).2) (snd d)

namespace Footprints

variable (f : Footprints g p u)

def Free (d : ℕ) (x : X) : Prop :=
  f.fst d ≠ some (u.tint x) ∧ f.snd d ≠ some (u.tint x)

theorem other (acc : V.Accurate u) (bound : d ≤ h) (diff : V.level x ≠ d) : f.Free d x := by
  have good := p.possible d bound
  have location := p.level d bound
  exact ⟨fun z => diff ((Copies.mark_level acc good (f.left _ bound) z).trans location.1),
    fun z => diff ((Copies.mark_level acc good.swap (f.right _ bound) z).trans location.2)⟩

theorem all_free (acc : V.Accurate u) (base : f.Free (V.level x) x) :
    ∀ d, d ≤ h → f.Free d x := by
  intro d bound
  by_cases e : V.level x = d
  · exact e ▸ base
  · exact f.other acc bound e

theorem survives (A : Advance p C) (acc : V.Accurate u) (r : C.Possible (name x) i) :
    ∀ d, d ≤ h → f.Free d x := by
  have c := A.progress r
  have le := A.height (name x)
  have old := g.levels x
  rw [← A.levels] at old
  apply f.all_free acc
  rw [old]
  exact ⟨g.untouched acc c.ae.swap (f.left _ le),g.untouched acc c.af.swap (f.right _ le)⟩

end Footprints

/-- The actual colors do not change during a commitment. Only pending
bits, the numerical data, and the availability of positions can change. -/
structure Erasure (A : Advance p C) (f : Footprints g p u) (v : Front X) : Prop where
  colors : v.tint = u.tint
  kept : ∀ x, v.keep x = true ↔ u.keep x = true ∧ A.survives (name x) ∧
    ∀ d, d ≤ h → f.Free d x
  roots : ∀ x, V.level x = 0 → (C.source (name x) = true ↔
    B.source (name x) = true ∧ A.survives (name x))

variable {A : Advance p C} {f : Footprints g p u}

namespace Erasure

variable (r : Erasure A f v)

include r

theorem thin (x : X) (hx : v.keep x = true) : u.keep x = true := ((r.kept x).mp hx).1

theorem available (x : X) (hx : v.keep x = true) : A.survives (name x) :=
  ((r.kept x).mp hx).2.1

omit r in
theorem old (g : Copies V B name) (A : Advance p C) (k : Restriction W C name) (pair : W.Possible x y) :
    V.Possible x y := g.equivalent.mpr (A.possible (k.possible pair))

theorem active (acc : V.Accurate u) (k : Restriction W C name)
    (pair : W.Possible x y) (permitted : A.survives (name x)) : v.keep x = true := by
  obtain ⟨_,old⟩ := old (g := g) (A := A) k pair
  exact (r.kept x).mpr ⟨acc.live _ _ _ old,permitted,
    f.survives A acc (k.possible pair)⟩


theorem source (acc : V.Accurate u) (k : Restriction W C name) (x : X)
    (zero : W.level x = 0) : v.keep x = W.source x ∧ v.tint x = x := by
  have level := (k.levels x).symm.trans zero
  have pre : B.level (name x) = 0 := A.levels ▸ level
  have prev := (g.levels x).trans pre
  obtain ⟨keep,tint⟩ := acc.source x prev
  rw [g.source] at keep
  refine ⟨?_,by rw [r.colors,tint]⟩
  rw [k.source]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro kv
    exact (r.roots x prev).mpr ⟨keep ▸ r.thin _ kv,r.available _ kv⟩
  · intro flag
    obtain ⟨was,ok⟩ := (r.roots x prev).mp flag
    obtain ⟨l,t⟩ := A.unused _ level flag
    obtain ⟨e,b,se,sb,_⟩ := p.source
    have left : B.Possible (p.pair 0).1 (name x) := ⟨_,.leaf e pre se was l.symm⟩
    have right : B.Possible (p.pair 0).2 (name x) := ⟨_,.leaf b pre sb was t.symm⟩
    refine (r.kept x).mpr ⟨keep.trans was,ok,f.all_free acc ?_⟩
    rw [prev]
    exact ⟨g.untouched acc left (f.left 0 (Nat.zero_le _)),
      g.untouched acc right (f.right 0 (Nat.zero_le _))⟩

theorem live (acc : V.Accurate u) (k : Restriction W C name)
    (x y : X) (xs : List (X × X)) (t : W.Route x y xs) : v.keep x = true := by
  apply r.active acc k ⟨_,t⟩
  cases t with
  | leaf zero _ hx =>
    rw [k.source] at hx
    have prev := (g.levels x).trans (A.levels ▸ (k.levels x).symm.trans zero)
    exact ((r.roots _ prev).mp hx).2
  | up c => exact (A.edge (k.cross.mp c)).1

end Erasure
end GMP.Panels.Board
