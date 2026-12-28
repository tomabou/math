import GMP.Near.Route.Covers
import GMP.Near.Virtual.Location

/-!
# The unique bottom cell at a point

The same base identifies the point in the two orientations, with the
routing arrows reversed. Its descriptor is computed from one lookup.
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

def bottomCell (x : Frame) (v i : ℕ) :=
  if x.id v ≤ x.N then full v else term v (decide (middle x.s (x.id v) ≤ i))

def route (x : Frame) := Relation.ReflTransGen (Feeds x)

variable {x : Frame} {R K u v k d i r : ℕ} {p q : Code}

theorem bottom_owner (x : Frame) (v i : ℕ) :
    name x (bottomCell x v i) = owner x.a v := by
  unfold bottomCell
  split <;> rfl

theorem bottom_spec (h : Ready x R K) (o : Location x.s x.a r i v) :
    Good x (bottomCell x v i) ∧ Base x (bottomCell x v i) ∧ zone x (bottomCell x v i) i := by
  unfold bottomCell
  split
  next leaf => exact ⟨.full o.live,.inr ⟨rfl,leaf⟩,(full_iff h).mpr o.owns⟩
  next fork =>
    have big := lt_of_not_ge fork
    exact ⟨.term o.live big,.inl rfl,(term_iff ..).mpr (o.terminal h.tree big)⟩

theorem Good.location (g : Good x p) (h : Ready x R K) (base : Base x p)
    (hit : zone x p i) :
    Location x.s x.a (name x p) i p.1 ∧ p = bottomCell x p.1 i := by
  cases g with
  | @full v live =>
    have leaf : x.id v ≤ x.N := (base.resolve_left (by simp [Route.full])).2
    refine ⟨location_of_leaf h.tree.reg live leaf ((full_iff h).mp hit),?_⟩
    exact (ite_eq_left leaf).symm
  | @term v b live big =>
    obtain ⟨loc,side⟩ := h.tree.terminal_stop live big ((term_iff ..).mp hit)
    refine ⟨loc,?_⟩
    change Route.term v b = bottomCell x v i
    rw [bottomCell,ite_eq_right big.not_ge]
    exact congrArg (Route.term v) side.symm
  | band _ | spine _ _ | relay _ => simp [Base,Route.band,Route.spine,Route.relay] at base

theorem route.owner (walk : route x p q) (h : Ready x R K) : name x p = name x q := by
  induction walk with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (edge.grows h).owner

theorem route.preserves (walk : route x p q) (h : Ready x R K) (hit : zone x p i) :
    zone x q i := by
  induction walk with
  | refl => exact hit
  | tail _ edge ih => exact (edge.grows h).subset ih

theorem reaches (h : Ready x R K) (o : Location x.s x.a r i v)
    (g : Good x q) (same : name x q = r) (hit : zone x q i) :
    route x (bottomCell x v i) q := by
  obtain ⟨p,good,base,yes,path⟩ := bottom g h hit
  obtain ⟨loc,eq⟩ := good.location h base yes
  rw [(route.owner path h).trans same] at loc
  rw [o.unique loc h.tree.reg,← eq]
  exact path

end GMP.Near.Route
