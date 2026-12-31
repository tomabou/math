import Rank2.Internal.Proposal

/-! Seven designated sites, possibly repeated. Their first four
entries are the two seed edges. A fixed number of forward/backward
tours certifies the isolation of each designated site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

abbrev Tag := Fin 7
abbrev Key := Tag × Bool
abbrev Names (m : ℕ) := Tag → Fin m

def index (u : Bool) : Tag := if u then 0 else 2

variable {m : ℕ} {K : Type}

def names (i j p q x y z : Fin m) : Names m := ![i,j,p,q,x,y,z]

def mate (s : Names m) (i : Tag) :=
  if i = 2 then s 3 else if s i = s 0 then s 1 else s 0

def oriented (W : Cells m K) (s : Names m) (d : Key) :=
  if d.2 then points W (s d.1) else flip (points W (s d.1))

structure Draft (W : Cells m K) [Field K] (V : Set (Fin m)) (s : Names m) : Prop where
  sub : ∀ i, s i ∈ V
  red : s 0 ≠ s 1
  blue : s 2 ≠ s 3
  initial : Seeds W (s 0) (s 1) (s 2) (s 3)
  failure : ¬Criteria W (Set.range s) (s 0) (s 1) (s 2) (s 3)

structure Ticket (m : ℕ) where
  sites : Names m
  a : Key → Fin m → Fin m
  b : Key → Fin m → Fin m

namespace Ticket

def root (T : Ticket m) (u : Bool) := T.sites (index u)
def other (T : Ticket m) (u : Bool) := mate T.sites (index u)
def path (T : Ticket m) (u : Bool) := T.b (index u,true)

def Valid (T : Ticket m) (W : Cells m K) (V : Set (Fin m)) :=
  ∀ d : Key, Tour (oriented W T.sites d) (V \ {T.sites d.1})
    (mate T.sites d.1) (T.a d) (T.b d)

end Ticket

variable [Field K] {W Z : Cells m K} {V : Set (Fin m)}
    {i j p q x y z : Fin m} {u : Bool} {T : Ticket m} {s : Names m}

theorem Draft.partner (h : Draft W V s) (a : Tag) : mate s a ∈ V \ {s a} := by
  unfold mate
  split
  · next he => rw [he]; exact ⟨h.sub _,h.blue.symm⟩
  · split
    · next he => rw [he]; exact ⟨h.sub _,h.red.symm⟩
    · next he => exact ⟨h.sub _,Ne.symm he⟩

theorem Draft.seed (h : Draft W V s) (u : Bool) :
    Color W u (s (index u)) (mate s (index u)) := by
  cases u
  · exact h.initial.blue
  · simpa [mate,index] using h.initial.red

omit [Field K] in
theorem Ticket.Valid.tour (h : T.Valid W V) (u : Bool) :
    Tour (points W (T.root u)) (V \ {T.root u}) (T.other u)
      (T.a (index u,true)) (T.path u) := h (index u,true)

omit [Field K] in
theorem Ticket.Valid.child (h : T.Valid W V) (d : Key) (l : Fin m) : T.b d l ∈ V :=
  ((h d).1.2 _ l.isLt).2.1.1

omit [Field K] in
theorem Ticket.Valid.parent (h : T.Valid W V) (d : Key) (l : Fin m) : T.a d l ∈ V :=
  (((h d).1.mono l.isLt.le).sub ((h d).1.2 _ l.isLt).1).1

omit [Field K] in
theorem Ticket.Valid.spread (h : T.Valid W V) (a : Tag) :
    Spread (points W (T.sites a)) (V \ {T.sites a}) :=
  Tour.strong (h (a,true)) (h (a,false))

theorem Ticket.Valid.embedded (h : T.Valid Z V) (hd : Draft W V T.sites)
    (hb : BothColors Z V) : Embedded Z V (Set.range T.sites) := by
  refine ⟨Set.range_subset_iff.mpr hd.sub,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
  exact (h.spread i).single hb (hd.sub i) (hd.sub j) he.symm

theorem Ticket.Valid.anchor (h : T.Valid Z V) (hd : Draft W V T.sites)
    (hb : BothColors Z V) : Anchor Z V (T.sites 0) :=
  ⟨hb,hd.sub _,fun _ hx he => (h.spread 0).single hb (hd.sub _) hx he⟩

theorem Ticket.Valid.reject (h : T.Valid Z V) (hd : Draft W V T.sites)
    (hb : BothColors Z V) (hk : Keeps W Z (Set.range T.sites))
    (hf : Four Z V i j p q) (hs : Spec Z i j i q) : False := by
  have hf' := h.embedded hd hb
  have hx (u : Tag) : T.sites u ∈ Set.range T.sites := ⟨u,rfl⟩
  have hg := hk.seeds (hx 0) (hx 1) (hx 2) (hx 3) hd.initial
    (hb.proper _ (hd.sub 0) _ (hd.sub 1)) (hb.proper _ (hd.sub 2) _ (hd.sub 3))
  have ha : Outer Z V true (T.sites 0) (T.sites 1) :=
    ⟨hg.red,hf'.2 _ (hx _) _ (hx _) hd.red⟩
  have hc : Outer Z V false (T.sites 2) (T.sites 3) :=
    ⟨hg.blue,hf'.2 _ (hx _) _ (hx _) hd.blue⟩
  have hv := hf.spec hb (hd.sub _) (hd.sub _) (hd.sub _) (hd.sub _) ha hc hs
  exact hd.failure (hk.criteria (hx 0) (hx 1) (hx 2) (hx 3) hd.initial hg
    (hb.criteria hf' (hd.sub _) (hd.sub _) (hd.sub _) (hd.sub _) ha hc hv))

end Rank2.Internal.Star
