import GMP.Time.Search.WireInheritance

/-!
# Direct outlet of an unmarked piece or marked singleton
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

attribute [local irreducible] spot readBit combine constCode dot paint

def markedAt (a : Site) (q : Ink) (i : ℕ) := marked a.board a.tree (marks a.board q) i
def large (a : Site) (i : ℕ) := Parcel.Large a.board (a.place i)
def held (a : Site) (q : Ink) (i : ℕ) := a.markedAt q i ∧ a.large i

def extra (a : Site) (q : Ink) (i : ℕ) :=
  let t := marks a.board q
  (constCode (paint a.board q (item t (score a.board a.tree t i).2)).1).1

def ordinary (a : Site) (q : Ink) (i : ℕ) := (spot ((a.board,a.place i),q)).1

def picks (a : Site) (q : Ink) (i r : ℕ) :=
  (¬a.markedAt q i ∧ r = a.ordinary q i) ∨
  (a.markedAt q i ∧ ¬a.large i ∧ r = a.extra q i)

def directOut (a : Site) (q : Ink) (y : Pattern) (i : ℕ) (w : Bool) (v : Pin) :=
  ∃ t, a.picks q i t ∧ v = .gate a.site i w y t

def matched (a : Site) (q : Ink) (y : Pattern) (f : ℕ) (k : TypeId) :=
  acceptsAt a.film y k (wash a.board q f)

def delivers (a : Site) (c f : ℕ) (k : TypeId) (E : Pin → Prop) :=
  ∃ v, E v ∧ a.carries c f k v

variable {q : Ink} {w : Bool}

theorem picks_iff : (∃ t, a.picks q i t) ↔ ¬a.held q i := by
  constructor
  · rintro ⟨t,⟨d,_⟩|⟨_,d,_⟩⟩ ⟨m,h⟩
    · exact d m
    exact d h
  intro v
  by_cases t : a.markedAt q i
  · exact ⟨_,.inr ⟨t,fun h => v ⟨t,h⟩,rfl⟩⟩
  exact ⟨_,.inl ⟨t,rfl⟩⟩

theorem directOut.live {v : Pin} (n : a.tree.node i) (u : a.directOut q y i w v) : a.live v := by
  obtain ⟨t,_,rfl⟩ := u
  exact ⟨rfl,n⟩

namespace Valid

variable (g : Valid a N K H)
include g

theorem ordinary_limit (n : a.tree.node i) (q : Ink) : a.ordinary q i < 32 :=
  (spot_price g.layout.toLayout g.graphic (g.tiling.bounded n) q).1

theorem picked (n : a.tree.node i) (m : a.picks q i t)
    (p : validInk N q) (r : f ≤ N) (x : regionAt a.board a.tree i f) :
    t < 34 ∧ value (readBit (a.directTag i f,t)) = wash a.board q f := by
  rcases m with ⟨out,rfl⟩|⟨inside,small,rfl⟩
  · have u := g.ordinary_limit n q
    have d := spot_exact g.layout.toLayout g.graphic (g.tiling.bounded n) p
      (outside_iff.mpr out)
    exact ⟨u.trans (by decide),(direct _ u).trans (d.evaluate r x)⟩
  have v := (leader_eq n inside).2
  have eq := Parcel.not_large small x v
  have z : (constCode (paint a.board q f).1).1 = a.extra q i := by
    exact congrArg (fun e => (constCode (paint a.board q e).1).1) eq
  rw [← z,constant]
  exact ⟨(constCode_price _).1,(paint_spec _ _ _ _ r).1⟩

end Valid

end GMP.Search.Wire.Site

