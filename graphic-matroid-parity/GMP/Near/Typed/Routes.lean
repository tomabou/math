import GMP.Near.Typed.Signature

/-!
# Ordinary points and their two directed graphs

A raw Boolean bit travels unchanged along a routing arc. The five-tap
point signature changes deterministically. The two additional signature
values 32 and 33 are reserved for small lists and are never routed.
-/

namespace GMP.Near.Typed

open GMP.Near.Route GMP.Near.Virtual GMP.Near.Sample

abbrev Vertex := Code × ℕ × Bool

def marked (x : Frame) (p : Code) (i : ℕ) (b : Bool) : Vertex := (p,label (x,p,i),b)

def fresh (p : Code) : Vertex := (p,32,false)
def early (p : Code) : Vertex := (p,33,false)

def Ordinary (x : Frame) (y : Vertex) := Good x y.1 ∧ y.2.1 < 32

structure Carries (x : Frame) (u v : Vertex) : Prop where
  edge : Feeds x u.1 v.1
  small : u.2.1 < 32
  large : v.2.1 < 32
  bit : u.2.2 = v.2.2
  sig : castType (x,u.1,v.1,u.2.1) = v.2.1

def dispatch (x : Frame) (forward : Bool) (u v : Vertex) :=
  if forward then Carries x v u else Carries x u v

def path (x : Frame) (forward : Bool) := Relation.ReflTransGen (dispatch x forward)

variable {x : Frame} {u v w : Vertex} {R K i : ℕ} {b f : Bool} {p q : Code}

theorem ordinary_mark (good : Good x p) (i : ℕ) (b : Bool) : Ordinary x (marked x p i b) :=
  ⟨good,label_lt _ _ _⟩

theorem carries (h : Sound x R K) (edge : Feeds x p q) (hit : zone x p i) (b : Bool) :
    Carries x (marked x p i b) (marked x q i b) :=
  ⟨edge,label_lt _ _ _,label_lt _ _ _,rfl,label_cast h edge hit⟩

theorem dispatch.src (edge : dispatch x f u v) : Ordinary x u := by
  cases f
  · exact ⟨edge.edge.source,edge.small⟩
  exact ⟨edge.edge.target,edge.large⟩

theorem dispatch.dst (edge : dispatch x f u v) : Ordinary x v := by
  cases f
  · exact ⟨edge.edge.target,edge.large⟩
  exact ⟨edge.edge.source,edge.small⟩

theorem path.swap (walk : path x f u v) : path x (!f) v u := by
  induction walk with
  | refl => exact .refl
  | tail _ edge ih =>
    apply Relation.ReflTransGen.head _ ih
    cases f <;> exact edge

theorem path.owner (walk : path x f u v) (h : Sound x R K) :
    name x u.1 = name x v.1 := by
  induction walk with
  | refl => rfl
  | tail _ edge ih =>
    refine ih.trans ?_
    cases f
    · exact (edge.edge.grows h.toReady).owner
    exact (edge.edge.grows h.toReady).owner.symm

theorem path.bit (walk : path x f u v) : u.2.2 = v.2.2 := by
  induction walk with
  | refl => rfl
  | tail _ edge ih =>
    refine ih.trans ?_
    cases f
    · exact edge.bit
    exact edge.bit.symm

theorem arrived (h : Sound x R K) (walk : path x false u v)
    (hit : zone x u.1 i) (sig : u.2.1 = label (x,u.1,i)) :
    zone x v.1 i ∧ v.2.1 = label (x,v.1,i) := by
  induction walk with
  | refl => exact ⟨hit,sig⟩
  | tail _ edge ih =>
    have c : Carries x _ _ := edge
    refine ⟨(c.edge.grows h.toReady).subset ih.1,?_⟩
    rw [← c.sig,ih.2]
    exact label_cast h c.edge ih.1

theorem deliver (h : Sound x R K) (walk : route x p q) (yes : zone x p i) (b : Bool) :
    path x false (marked x p i b) (marked x q i b) := by
  induction walk with
  | refl => exact .refl
  | tail prev edge ih =>
    exact ih.tail (carries h edge (route.preserves prev h.toReady yes) b)

theorem cover (h : Sound x R K) {r v : ℕ} (o : Location x.s x.a r i v)
    (g : Good x q) (same : name x q = r) (hit : zone x q i) (b : Bool) :
    path x false (marked x (bottomCell x v i) i b) (marked x q i b) :=
  deliver h (Route.reaches h.toReady o g same hit) (bottom_spec h.toReady o).2.2 b

end GMP.Near.Typed
