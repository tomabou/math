import GMP.Near.Virtual.Regions

/-!
# Locating a leaf by its deepest retained ancestor
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample GMP.Cluster.Inorder

structure Location (s : Store) (a : Tape) (r i v : ℕ) : Prop where
  live : Live a v
  owner : Sample.owner a v = r
  owns : ownsAt s a v i
  lowest : ∀ {w}, Live a w → Sample.owner a w = r → ownsAt s a w i → Above s a w v

def rankKey (s : Store) (i : ℕ) := pos s (leafNode s i).1

variable {s : Store} {a q c : Tape} {R N K H u v w r i j : ℕ} {z : Journal}
  {b : Array ℕ} {d : Bool}

theorem rankKey_eq (tree : Physical s N K H) (hi : Valid N i) :
    rankKey s i = 2*i-1 := by rw [rankKey,leaf_pos tree.toLayout (tree.rank _ hi).1,
      (tree.rank _ hi).2]

theorem rankKey_iff (tree : Physical s N K H) (hi : Valid N i) :
    Zone s j (rankKey s i) ↔ owns s j i := by
  rw [rankKey_eq tree hi]
  have pos := hi.1
  unfold Zone owns Node.owns
  omega

theorem Anchor.location (p : Anchor s a r (rankKey s i) v)
    (tree : Physical s N K H) (hi : Valid N i) : Location s a r i v := by
  refine ⟨p.1.1,p.1.2.1,(rankKey_iff tree hi).mp p.1.2.2,?_⟩
  intro w live own yes
  exact p.2 _ ⟨live,own,(rankKey_iff tree hi).mpr yes⟩

theorem Location.unique (p : Location s a r i v) (q : Location s a r i w)
    (reg : Registry s R N K H a) : v = w :=
  (q.lowest p.live p.owner p.owns).antisymm (p.lowest q.live q.owner q.owns) reg p.live q.live

theorem location_of_stop (reg : Registry s R N K H a) (hv : Live a v) (own : ownsAt s a v i)
    (stop : ∀ w, Live a w → Strict s a v w → ¬ownsAt s a w i) :
    Location s a (owner a v) i v := by
  refine ⟨hv,rfl,own,?_⟩
  intro w live eq yes
  rcases reg.tree.comparable (reg.valid live).2 (reg.valid hv).2 yes own with up|down
  · exact ⟨eq,up⟩
  by_cases same : v = w
  · subst w
    exact Above.refl ..
  exact (stop w live ⟨⟨eq.symm,down⟩,same⟩ yes).elim

theorem location_of_leaf (reg : Registry s R N K H a) (hv : Live a v)
    (leaf : idAt a v ≤ N) (own : ownsAt s a v i) : Location s a (owner a v) i v := by
  apply location_of_stop reg hv own
  intro w live up
  exact ((up.port reg hv live).1.not_ge leaf).elim

theorem Binary.terminal_stop (h : Binary s a R N K H z c) (hv : Live a v)
    (big : N < idAt a v) (hit : Search.Geometry.region s (terminal s a c v d) i) :
    Location s a (owner a v) i v ∧ decide (middle s (idAt a v) ≤ i) = d := by
  have side := ((h.reg.tree.direction (h.reg.valid hv).2 big d).mp hit.1).2
  refine ⟨location_of_stop h.reg hv (h.terminal_inside hv big hit) ?_,side⟩
  intro w hw up owns
  have dir := up.direction h.reg hv hw owns
  have anc := (up.port h.reg hv hw).2
  rw [← dir,side] at anc
  exact hit.2 ((h.descend hv hw big up.1.1 anc).2.owns owns)

theorem Location.terminal (p : Location s a r i v) (h : Binary s a R N K H z c)
    (big : N < idAt a v) :
    Search.Geometry.region s (Virtual.terminal s a c v (decide (middle s (idAt a v) ≤ i))) i := by
  let d := decide (middle s (idAt a v) ≤ i)
  refine ⟨(h.reg.tree.direction (h.reg.valid p.live).2 big d).mpr ⟨p.owns,rfl⟩,?_⟩
  intro yes
  have own : ownsAt s a (child c v d) i := yes
  have live := own.live h.reg
  have edge := ((h.get (h.reg.positive live)).mp rfl).1
  have up := (edge.upper h.toLinked).2
  have back := p.lowest live (up.1.1.symm.trans p.owner) own
  exact up.2 (up.1.antisymm back h.reg p.live live)

theorem Transcript.rank (h : Transcript s a q R N K H b z) (hj : j < q.size)
    (eq : item q j = (r,rankKey s i)) (hi : Valid N i) :
    Location s a r i (current z (probe a j)) := by
  have loc := h.lookup hj
  rw [eq] at loc
  exact loc.location h.linked.reg.tree hi

end GMP.Near.Virtual
