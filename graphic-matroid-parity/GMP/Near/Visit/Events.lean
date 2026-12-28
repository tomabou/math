import GMP.Near.Digits.Cover

/-!
# Event indices for a fixed tuple of marked ranks

For b ranks we keep b² lookups. A diagonal lookup is the last
retained ancestor of a rank. An off-diagonal lookup is the last
retained ancestor common to two ranks. The owner's root is one
additional event. The tables may be shared across records.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Cluster.Inorder GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route

abbrev Marks := ℕ × Tape
abbrev Answers := ℕ × Array ℕ
abbrev Book := ℕ × Marks × Answers

def atRank (m : Marks) (i : ℕ) := (item m.2 (m.1+i)).2
def answer (a : Answers) (i : ℕ) := a.2[a.1+i]?.getD 0

def vertex (b : ℕ) (t : Book) (j : ℕ) :=
  if j = b*b then t.1+1 else answer t.2.2 j

def point (b : ℕ) (t : Book) (i : ℕ) := vertex b t (i*b+i)

def key (s : Store) (m : Marks) (b j : ℕ) :=
  pos s (pivot s (atRank m (j/b)) (atRank m (j%b)))

structure Index (x : Frame) (R b : ℕ) (t : Book) : Prop where
  positive : 0 < b
  owner : t.1 < R
  ranks : ∀ i < b, Valid x.N (atRank t.2.1 i)
  lookup : ∀ j < b*b, Anchor x.s x.a t.1 (key x.s t.2.1 b j) (answer t.2.2 j)

def Here (x : Frame) (r u : ℕ) := Live x.a u ∧ owner x.a u = r

structure Joint (x : Frame) (r e f v : ℕ) : Prop where
  here : Here x r v
  left : ownsAt x.s x.a v e
  right : ownsAt x.s x.a v f
  least : ∀ {u}, Here x r u → ownsAt x.s x.a u e → ownsAt x.s x.a u f → Above x.s x.a u v

variable {x : Frame} {R K b u v i j e f r : ℕ} {t : Book}

theorem Joint.of_anchor (h : Route.Ready x R K) (a : Valid x.N e) (c : Valid x.N f)
    (p : Anchor x.s x.a r (pos x.s (pivot x.s e f)) v) : Joint x r e f v := by
  obtain ⟨hp,l,g,least⟩ := h.tree.reg.tree.pivot a c
  have iff (w) (hw : Live x.a w) := zone_iff h.tree.reg.tree.toLayout
    (h.tree.reg.valid hw).2 hp
  have up := (iff v p.1.1).mp p.1.2.2
  refine ⟨⟨p.1.1,p.1.2.1⟩,up.owns l,up.owns g,?_⟩
  intro u hu yes yes'
  exact p.2 u ⟨hu.1,hu.2,(iff u hu.1).mpr (least _ (h.tree.reg.valid hu.1).2 yes yes')⟩

theorem Joint.location (a : Joint x r e e v) : Location x.s x.a r e v :=
  ⟨a.here.1,a.here.2,a.left,fun live own yes => a.least ⟨live,own⟩ yes yes⟩

theorem Index.event (q : Index x R b t) (h : Route.Ready x R K) (hj : j ≤ b*b) :
    Here x t.1 (vertex b t j) := by
  rcases hj.eq_or_lt with eq|lt
  · rw [vertex,ite_eq_left eq]
    exact ⟨h.tree.reg.root_live q.owner,congrArg Prod.fst (h.tree.reg.root _ q.owner)⟩
  rw [vertex,ite_eq_right lt.ne]
  exact ⟨(q.lookup _ lt).1.1,(q.lookup _ lt).1.2.1⟩

theorem pair_lt (hi : i < b) (hj : j < b) : i*b+j < b*b := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right b hi)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left hj _

theorem pair_div (i : ℕ) (hj : j < b) : (i*b+j)/b = i := by
  rw [Nat.mul_comm i,Nat.mul_add_div (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.add_zero]

theorem pair_mod (i : ℕ) (hj : j < b) : (i*b+j)%b = j := by
  rw [Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem Index.pair (q : Index x R b t) (h : Route.Ready x R K) (hi : i < b) (hj : j < b) :
    Joint x t.1 (atRank t.2.1 i) (atRank t.2.1 j) (vertex b t (i*b+j)) := by
  have lt := pair_lt hi hj
  have k := q.lookup _ lt
  rw [key,pair_div _ hj,pair_mod _ hj] at k
  rw [vertex,ite_eq_right lt.ne]
  exact Joint.of_anchor h (q.ranks _ hi) (q.ranks _ hj) k

theorem Index.location (q : Index x R b t) (h : Route.Ready x R K) (hi : i < b) :
    Location x.s x.a t.1 (atRank t.2.1 i) (point b t i) :=
  (q.pair h hi hi).location

theorem Index.root (q : Index x R b t) (h : Route.Ready x R K) (hi : Valid x.N i) :
    ownsAt x.s x.a (vertex b t (b*b)) i := by
  rw [ownsAt,vertex,ite_eq_left rfl,idAt,h.tree.reg.root _ q.owner]
  exact h.tree.reg.tree.root hi

end GMP.Near.Visit
