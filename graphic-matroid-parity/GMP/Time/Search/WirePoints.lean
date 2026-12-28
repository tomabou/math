import GMP.Time.Search.WireArms

/-!
# Direct outlets at marked singleton leaves
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

abbrev Points := ZoneEnv × Four

def point (z : Points × ℕ) : Run Lane :=
  Cost.bind (Flight.selectRank ((false,0),z.1.2,z.2)) fun i =>
  contact ((z.1.1.1,i),z.1.1.2,true,false)

theorem point_expr : Expr Bit point := by certify_cost [Flight.selectRank_expr,contact_expr]

def ends : Press Points := ⟨point,point_expr⟩

def markedGate (a : Site) (x : ℕ) (q : Ink) (y : Pattern) (b : Four) (j : ℕ) :=
  channel a (item b j) x y true false q

structure Owners (a : Site) (N : ℕ) (q : Ink) (b : Four) : Prop where
  agree : Aligned a.board K H a.tree (marks a.board q) b a.height
  complete : ∀ i, a.tree.leaf i → a.markedAt q i → ∃ j < 4, item b j = i

variable {b : Four}

theorem Owners.of_index {o : Parcel.Directory} (_g : Set a N K H m)
    (z : Indexed a.board N a.tree o)
    (w : Aligned a.board K H a.tree (marks a.board q) b a.height) :
    Owners (K:=K) (H:=H) a N q b := by
  refine ⟨w,?_⟩
  rintro i n ⟨t,d,m⟩
  exact ⟨t,d,(z.unique (w t d).leaf (w t d).present).symm.trans (z.unique n m)⟩

theorem Owners.cover (w : Owners (K:=K) (H:=H) a N q b)
    (x : ℕ) (y : Pattern) (u v : Pin) :
    sink x (a.points q y) u v ↔ ∃ j < 4, markedGate a x q y b j u v := by
  constructor
  · rintro ⟨⟨i,n,m,d⟩,r⟩
    obtain ⟨j,z,rfl⟩ := w.complete i n m
    exact ⟨_,z,⟨by simp,d⟩,r⟩
  rintro ⟨j,z,⟨_,d⟩,r⟩
  exact ⟨⟨_,(w.agree j z).leaf,⟨_,z,(w.agree j z).present⟩,d⟩,r⟩

theorem ends_spec (g : Set a N K H m) (w : Owners (K:=K) (H:=H) a N q b)
    (p : validInk N q) (x : ℕ) (y : Pattern) :
    ends.Copies (env a m x y q,b) 4 16574 (markedGate a x q y b) := by
  intro j h
  obtain ⟨r,c⟩ := Flight.selectRank_spec false 0 j b
  change _ = item b j at r
  have d := contact_spec (g.given (w.agree j h).leaf.1) p x y true false
  simp only [ends,point,Cost.bind,r]
  refine ⟨d.1,?_⟩
  have t := d.2
  unfold request at t
  dsimp only [env]
  omega

end GMP.Search.Wire.Print

