import GMP.Near.Codec.First

/-!
# Logical offers at the two ends of a routing path

A point row uses the false copy. A point query offers both copies
and reports the copy it chose. A path row chooses a copy according
to its computed bit. A path query uses the false copy and reports
the computed bit. Both directions have just one fresh small vertex
per terminal.
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Visit GMP.Near.Route GMP.Near.Typed

def foot {k : ℕ} (x : Frame) (a : Entry k) :=
  bottomCell x (Visit.point (arity k) a.1 0) a.2.1

def color {k : ℕ} (x : Frame) (a : Entry k) (p : Code) (j : ℕ) :=
  combine x p j (selector k (x,p,a.2.2))

def lower {k : ℕ} (row : Bool) (x : Frame) (a : Entry k) (c : Bool) :=
  marked x (foot x a) a.2.1 (if row then false else c)

def upper {k : ℕ} (row : Bool) (x : Frame) (a : Entry k) (p : Code) (j : ℕ) : Vertex :=
  (p,j,if row then color x a p j else false)

def LeafOffer {k : ℕ} (row : Bool) (x : Frame) (a : Entry k) (v : Vertex) (c : Bool) :=
  v = lower row x a c ∨ ((foot x a).2.1 = 1 ∧ v = fresh (foot x a))

def PathOffer {k : ℕ} (row : Bool) (x : Frame) (a : Entry k) (v : Vertex) (c : Bool) :=
  ∃ p, Selected x a.1 (arity k) p ∧
    ((¬Fragile x a.1.2.1 (arity k) p ∧
      ∃ j < 32, v = upper row x a p j ∧ (row = false → c = color x a p j)) ∨
     (Fragile x a.1.2.1 (arity k) p ∧ v = fresh p))

def Offer {k : ℕ} (f row : Bool) (x : Frame) (a : Entry k) (v : Vertex) (c : Bool) :=
  if f then LeafOffer row x a v c else PathOffer row x a v c

variable {x : Frame} {R K k i j : ℕ} {a b : Entry k} {f d c e : Bool}
    {p q : Code} {u v : Vertex}

theorem Loaded.at_point (aok : Loaded x R true a) (h : Sound x R K) :
    Location x.s x.a a.1.1 a.2.1 (Visit.point (arity k) a.1 0) := by
  have l := aok.index.location h.toReady (arity_pos _)
  rw [aok.trace.point] at l
  exact l

theorem Loaded.foot_ok (aok : Loaded x R true a) (h : Sound x R K) :
    Good x (foot x a) ∧ Base x (foot x a) ∧ zone x (foot x a) a.2.1 :=
  bottom_spec h.toReady (aok.at_point h)

theorem Loaded.foot_name (aok : Loaded x R true a) (h : Sound x R K) :
    name x (foot x a) = a.1.1 := (bottom_owner ..).trans (aok.at_point h).owner

theorem Loaded.hit_terminal (aok : Loaded x R true a) (h : Sound x R K)
    (g : Good x p) (eq : name x p = a.1.1) (tag : p.2.1 = 1)
    (yes : zone x p a.2.1) : foot x a = p := by
  obtain ⟨loc,id⟩ := g.location h.toReady (.inl tag) yes
  rw [eq] at loc
  unfold foot
  rw [(aok.at_point h).unique loc h.tree.reg]
  exact id.symm

theorem Offer.descriptor (o : Offer f d x a u c) (aok : Loaded x R f a) (h : Sound x R K) :
    Good x u.1 ∧ name x u.1 = a.1.1 ∧
    (u.2.1 < 32 ∨ u = fresh u.1 ∧ u.1.2.1 = 1) := by
  cases f
  · obtain ⟨p,g,(⟨_,j,lt,rfl,_⟩|⟨z,rfl⟩)⟩ := (show PathOffer d x a u c from o)
    · exact ⟨g.1,g.2.1,.inl lt⟩
    exact ⟨g.1,g.2.1,.inr ⟨rfl,z.1⟩⟩
  rcases (show LeafOffer d x a u c from o) with rfl|⟨z,rfl⟩
  · exact ⟨(aok.foot_ok h).1,aok.foot_name h,.inl (label_lt ..)⟩
  exact ⟨(aok.foot_ok h).1,aok.foot_name h,.inr ⟨rfl,z⟩⟩

theorem Offer.sparse (o : Offer f d x a u c) (aok : Loaded x R f a) (h : Sound x R K)
    (small : 32 ≤ u.2.1) : Touched x a.1.2.1 (arity k) u.1 := by
  cases f
  · obtain ⟨p,_,(⟨_,j,lt,rfl,_⟩|⟨z,rfl⟩)⟩ := (show PathOffer d x a u c from o)
    · exact (lt.not_ge small).elim
    exact z.2
  rcases (show LeafOffer d x a u c from o) with rfl|⟨_,rfl⟩
  · exact ((label_lt x (foot x a) a.2.1).not_ge small).elim
  exact ⟨0,arity_pos _,by rw [aok.trace.point]; exact (aok.foot_ok h).2.2⟩

end GMP.Near.Codec
