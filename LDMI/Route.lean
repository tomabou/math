import LDMI.Partial

/-! Ordered exits, routing certificates and their transport. Fixed-hole
certificates in §11 are existential only. They occupy no algorithmic space. -/

open Finset
namespace LDMI

structure Route (V : Type*) where
  set : Finset V
  m : V → V

structure Menu (V : Type*) where
  keys : Finset V
  lt : V → V → Bool
  path : V → Finset V

variable {V K W : Type*} [DecidableEq V]
  [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {f : Frame V} {x y b h : V} {s t J P L : Finset V} {A B : Mat V K}
  {d g : Dual V W} {p : Route V} {u : Menu V} {m : V → V}
set_option linter.unusedSectionVars false

/-- The strict order is a table of individual comparison bits. -/
structure Ordered (s : Finset V) (lt : V → V → Bool) : Prop where
  trich : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → lt x y ∨ lt y x
  irrefl : ∀ x ∈ s, ¬lt x x
  trans : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, lt x y → lt y z → lt x z

theorem Ordered.asymm {lt : V → V → Bool} (o : Ordered s lt) (hx : x ∈ s) (hy : y ∈ s)
    (e : lt x y) : ¬lt y x :=
  fun h => o.irrefl x hx (o.trans x hx y hy x hx e h)

theorem Ordered.sub {lt : V → V → Bool} (o : Ordered s lt) (e : t ⊆ s) : Ordered t lt :=
  ⟨fun _ hi _ hj => o.trich _ (e hi) _ (e hj),fun _ hi => o.irrefl _ (e hi),
    fun _ hi _ hj _ hk => o.trans _ (e hi) _ (e hj) _ (e hk)⟩

def Menu.suffix (u : Menu V) (x : V) := u.keys.filter fun i => ¬u.lt i x

@[simp,grind =] theorem Menu.mem_suffix : y ∈ u.suffix x ↔ y ∈ u.keys ∧ ¬u.lt y x :=
  mem_filter

def Menu.point (b : V) : Menu V := ⟨{b},fun _ _ => false,fun _ => {b}⟩

/-- The designated pairing leaves precisely x open. Every cut in J
which is used, including those of price zero, sees exactly one port. -/
structure OpenRoute (d : Dual V W) (A : Mat V K) (J : Finset V) (x : V) (p : Route V) : Prop where
  mem : x ∈ p.set
  hole : p.m x = x
  pm : Match (d.Tight A) (p.set.erase x) p.m
  sharp : ∀ k ∈ J, (p.set ∩ d.inside k).Nonempty → (ports (p.set ∩ d.inside k) p.m).card = 1

/-- Uniqueness with holes restricted to an allowed set. -/
structure Locked (d : Dual V W) (A : Mat V K) (J : Finset V)
    (x : V) (allow : Finset V) (p : Route V) : Prop extends OpenRoute d A J x p where
  force : ∀ m, Legal d A J p.set m → ports p.set m ⊆ allow →
    ports p.set m = {x} ∧ ∀ i ∈ p.set.erase x, m i = p.m i

theorem OpenRoute.ports_eq (h : OpenRoute d A J x p) : ports p.set p.m = {x} :=
  one_port h.pm.toPaired (mem_ports.mpr ⟨h.mem,Or.inl h.hole⟩)

theorem OpenRoute.legal (h : OpenRoute d A J x p) : Legal d A J p.set p.m := by
  constructor
  · constructor
    · intro i hi _ hn
      apply h.pm.edge
      exact mem_erase.mpr ⟨by have := h.hole; grind,hi⟩
    · intro i hi _ hn
      exact h.pm.inv (mem_erase.mpr ⟨by have := h.hole; grind,hi⟩)
  · intro k hk _
    by_cases ne : (p.set ∩ d.inside k).Nonempty
    · exact (h.sharp k hk ne).le
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [ports]

theorem OpenRoute.odd (h : OpenRoute d A J x p) : p.set.card % 2 = 1 := by
  simpa [h.ports_eq] using h.legal.partialM.parity.symm

theorem Locked.narrow (h : Locked d A J x s p) (sub : t ⊆ s) : Locked d A J x t p :=
  ⟨h.toOpenRoute,fun m hm e => h.force m hm (e.trans sub)⟩

/-- Completing the root of a flower restores a union of pairs. -/
structure Carries (f : Frame V) (d : Dual V W) (b : V) (s : Finset V) : Prop where
  sub : s ⊆ d.inside b
  tip : f.mate b ∈ s
  paired : Paired f.mate (insert b s)
  covers : ∀ k ∈ d.below b, (s ∩ d.inside k).Nonempty → k ∈ s

structure Routed (f : Frame V) (d : Dual V W) (A : Mat V K)
    (b : V) (u : Menu V) : Prop where
  keys : u.keys ⊆ d.inside b
  hidden : f.mate b ∉ u.keys
  real : (u.keys ∩ f.real).Nonempty
  order : Ordered u.keys u.lt
  route : ∀ x ∈ u.keys, Carries f d b (u.path x) ∧
    ∃ m, Locked d A (d.below b) x (u.suffix x) ⟨u.path x,m⟩
  fixed : ∀ i ∈ d.reals f b, ∃ x ∈ ({i,f.mate i} : Finset V), ∃ p : Route V,
    Carries f d b p.set ∧ Locked d A (d.below b) x {x} p

/-- A routed flower strictly enlarges the real support of every child. -/
def Rich (f : Frame V) (d : Dual V W) (b : V) : Prop :=
  ∀ k ∈ d.below b, ∃ i ∈ d.reals f b, i ∉ d.inside k

structure Ready (f : Frame V) (d : Dual V W) (A : Mat V K) (L : Finset V)
    (b : V) (u : Menu V) : Prop extends Routed f d A b u where
  rich : Rich f d b
  boundary : ∀ i ∈ d.inside b, i ≠ f.mate b → ∀ j ∈ L,
    j ∉ d.inside b → Edge A i j → i ∈ u.keys

def Equipped (f : Frame V) (r : State V K W) (U : V → Menu V) (J : Finset V) :=
  ∀ b ∈ J, Ready f r.d r.A (r.live f) b (U b)

/-- All transport here uses the same live coordinates. Graft is implemented
in place, up to the harmless scaling of the two helper coordinates. -/
structure Keeps (f : Frame V) (r r' : State V K W) (b : V) : Prop where
  inside : r'.d.inside b = r.d.inside b
  below : r'.d.below b = r.d.below b
  child : ∀ k ∈ r.d.below b, r'.d.inside k = r.d.inside k
  price : ∀ k ∈ r.d.below b, 0 < r.d.q k → 0 < r'.d.q k
  edges : ∀ i ∈ r.d.inside b, ∀ j ∈ r.d.inside b,
    r'.d.Tight r'.A i j ↔ r.d.Tight r.A i j
  closed : ∀ i ∈ r.d.inside b, i ≠ f.mate b →
    (∀ j ∈ r.live f, j ∉ r.d.inside b → r.A i j = 0) →
    ∀ j ∈ r'.live f, j ∉ r.d.inside b → r'.A i j = 0

namespace Keeps
variable {r r' : State V K W} (k : Keeps f r r' b)
include k

theorem carries (h : Carries f r.d b s) : Carries f r'.d b s := by
  refine ⟨by rw [k.inside]; exact h.sub,h.tip,h.paired,?_⟩
  rw [k.below]
  intro t ht
  rw [k.child t ht]
  exact h.covers _ ht

theorem locked (sub : p.set ⊆ r.d.inside b) (h : Locked r.d r.A (r.d.below b) x s p) :
    Locked r'.d r'.A (r'.d.below b) x s p := by
  rw [k.below]
  refine ⟨⟨h.mem,h.hole,?_,?_⟩,?_⟩
  · exact h.pm.mono fun i hi j hj e =>
      (k.edges i (sub (mem_erase.mp hi).2) j (sub (mem_erase.mp hj).2)).mpr e
  · intro t ht
    rw [k.child t ht]
    exact h.sharp t ht
  · intro n hn
    apply h.force n
    exact hn.transport (fun i hi j hj => (k.edges i (sub hi) j (sub hj)).mp)
      (Subset.refl _) (fun i hi => (k.child i hi).symm) k.price

theorem ready (h : Ready f r.d r.A (r.live f) b u) : Ready f r'.d r'.A (r'.live f) b u := by
  refine ⟨⟨by rw [k.inside]; exact h.keys,h.hidden,h.real,h.order,?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨c,m,e⟩ := h.route x hx
    exact ⟨k.carries c,m,k.locked c.sub e⟩
  · unfold Dual.reals
    rw [k.inside]
    intro i hi
    obtain ⟨x,hx,p,c,e⟩ := h.fixed i hi
    exact ⟨x,hx,p,k.carries c,k.locked c.sub e⟩
  · unfold Rich
    rw [k.below]
    intro t ht
    rw [k.child t ht]
    unfold Dual.reals
    rw [k.inside]
    exact h.rich t ht
  · rw [k.inside]
    intro i hi ne j hj nj he
    by_contra hn
    apply he
    exact k.closed i hi ne (fun z hz nz =>
      not_ne_iff.mp (fun e => hn (h.boundary _ hi ne z hz nz e))) j hj nj

end Keeps
end LDMI
