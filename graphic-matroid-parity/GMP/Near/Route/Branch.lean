import GMP.Near.Route.Split

/-!
# The four constituents of a retained fork
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

def direction (x : Frame) (v : ℕ) := side x.s x.a (x.par v) v
def sibling (x : Frame) (v : ℕ) := x.down (x.par v) (!direction x v)

variable {x : Frame} {R K v u w i : ℕ} {b d : Bool}

theorem Ready.down (h : Ready x R K) (hv : Live x.a (x.down u d)) :
    Neighbor x.s x.a x.z u d (x.down u d) :=
  (h.tree.get (h.tree.reg.positive hv)).mp rfl

theorem Ready.branch (h : Ready x R K) (p : Child x.a x.z u v) : x.N < x.id u := by
  have up := p.upper h.tree.toLinked
  exact (up.2.port h.tree.reg up.1 p.1).1

theorem Ready.own (h : Ready x R K) (p : Child x.a x.z u v) : x.down u (direction x v) = v := by
  have par : x.par v = u := p.2.2
  unfold direction
  rw [par]
  exact h.tree.child_id ⟨p,rfl⟩

theorem Ready.parent_of (h : Ready x R K) (p : Child x.a x.z u v) :
    x.par v = u ∧ owner x.a v = owner x.a u :=
  ⟨p.2.2,(p.upper h.tree.toLinked).2.1.1.symm⟩

theorem Ready.neighbor (h : Ready x R K) (hv : Live x.a (x.down u d)) :
    x.par (x.down u d) = u ∧ direction x (x.down u d) = d := by
  have p := h.down hv
  have par : x.par (x.down u d) = u := p.1.2.2
  exact ⟨par,by rw [direction,par]; exact p.2⟩

theorem Ready.sibling (h : Ready x R K) (p : Child x.a x.z u v)
    (hw : Live x.a (Route.sibling x v)) :
    Child x.a x.z u (Route.sibling x v) ∧ Route.sibling x (Route.sibling x v) = v := by
  have q := h.down hw
  obtain ⟨par,side⟩ := h.neighbor hw
  change x.par (Route.sibling x v) = x.par v at par
  change direction x (Route.sibling x v) = (!direction x v) at side
  have eq : x.par v = u := p.2.2
  rw [eq] at q
  refine ⟨by rw [Route.sibling,eq]; exact q.1,?_⟩
  rw [Route.sibling,par,side,Bool.not_not,eq,h.own p]

theorem Ready.sibling_exclusive (h : Ready x R K) (p : Child x.a x.z u v)
    (yes : ownsAt x.s x.a (Route.sibling x v) i) : ¬ ownsAt x.s x.a v i := by
  intro both
  have left := p.upper h.tree.toLinked
  obtain ⟨q,_⟩ := h.sibling p (yes.live h.tree.reg)
  have right := q.upper h.tree.toLinked
  have a := left.2.direction h.tree.reg left.1 p.1 both
  have b := right.2.direction h.tree.reg left.1 q.1 yes
  have dir := h.neighbor (yes.live h.tree.reg)
  have eq : x.par v = u := p.2.2
  have flip : direction x (Route.sibling x v) = (!direction x v) := dir.2
  have wrong : direction x v = (!direction x v) := by
    conv => rhs; rw [← flip]
    rw [direction,direction,show x.par (Route.sibling x v) = u from q.2.2,eq]
    exact a.symm.trans b
  cases val : direction x v <;> simp [val] at wrong

theorem Ready.exclusive (h : Ready x R K) (p : Child x.a x.z u v)
    (yes : zone x (term u b) i) : ¬ ownsAt x.s x.a v i := by
  intro both
  have left := p.upper h.tree.toLinked
  have side := left.2.direction h.tree.reg left.1 p.1 both
  have hit := (term_iff ..).mp yes
  have dir := ((h.tree.reg.tree.direction (h.tree.reg.valid left.1).2 (h.branch p) b).mp hit.1).2
  have eq : GMP.Near.Virtual.child x.c u b = v := h.tree.child_id ⟨p,side.symm.trans dir⟩
  have no : ¬ownsAt x.s x.a (GMP.Near.Virtual.child x.c u b) i := hit.2
  exact no (eq.symm ▸ both)

theorem Band.unit (p : Band x v 0 1) (h : Ready x R K) :
    Child x.a x.z (x.par v) v ∧ x.ancestor v 0 1 = x.par v := by
  have child := h.child p.live (by have := p.fit; simp at this; omega)
  have par : AtDepth x.s x.a x.z v (x.dep v-1*x.D^0) (x.par v) :=
    ⟨(child.upper h.tree.toLinked).1,(child.upper h.tree.toLinked).2.1,by
      rw [pow_zero,one_mul,Frame.dep,child.depth_eq h.tree.toLinked,Nat.add_sub_cancel]⟩
  exact ⟨child,(p.endpoint h).unique par h.tree.toLinked p.live⟩

theorem Band.unit_iff (p : Band x v 0 1) (h : Ready x R K) :
    zone x (band v 0 1) i ↔ ownsAt x.s x.a (x.par v) i ∧ ¬ownsAt x.s x.a v i := by
  rw [band_iff,(p.unit h).2]

theorem Band.unit_cover (p : Band x v 0 1) (h : Ready x R K) (hit : zone x (band v 0 1) i) :
    (∃ b, zone x (term (x.par v) b) i) ∨ zone x (full (sibling x v)) i := by
  obtain ⟨inParent,outside⟩ := (p.unit_iff h).mp hit
  have c := (p.unit h).1
  have live := (c.upper h.tree.toLinked).1
  obtain ⟨b,choice⟩ := (h.tree.split live (h.branch c)).mp inParent
  rcases choice with yes|other
  · exact .inl ⟨b,(term_iff ..).mpr yes⟩
  have ne : b ≠ direction x v := by
    rintro rfl
    have eq : GMP.Near.Virtual.child x.c (x.par v) (direction x v) = v := h.own c
    rw [eq] at other
    exact outside other
  have eq : (!direction x v) = b := by cases b <;> cases hv : direction x v <;> simp [hv] at ne ⊢
  right
  rw [full_iff h,sibling,eq]
  exact other

end GMP.Near.Route
