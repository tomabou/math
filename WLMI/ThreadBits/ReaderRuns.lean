import WLMI.ThreadBits.EpochStep

/-! # A state invariant for higher-order readers in the crossing pipeline -/
noncomputable section
namespace WLMI.ThreadBits.Readers
open WLMI.Model WLMI.Flow
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link Program pair vec stack opt same)
variable {K U V P X Y Z Q : Type} [Field K] [DecidableEq K] {C : Machine K}
    {ε ρ j n t u h b : ℕ}
    {I : Link U U} {D : U → Prop} {J : Link X X} {S : X → Prop}
    {H : Link Y Y} {A : Y → Prop} {W : Link Z Z} {B : Z → Prop}
    {G : Link V V} {E : Link Q Q} {F : Q → Prop} {T : Link P P} {R : P → Prop}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Paid (C : Machine K) (j : ℕ) (J : Link X X) (S : X → Prop) (H : Link Y Y)
    (A : Y → Prop) (p : Pull K X Y) : Prop where
  twin : Program C.link J (pair H J) p p
  safe : ∀ x, S x → C.safe j (tree p) (J.repr x)
  next : ∀ x, S x → S (p.run x).1.2
  get : ∀ x, S x → A (p.run x).1.1

structure Bound (C : Machine K) (j : ℕ) (I : Link U U) (D : U → Prop)
    (J : Link X X) (S : X → Prop) (H : Link Y Y) (A : Y → Prop)
    (r : Reader K U X Y t) (L : Link r.State r.State) (M : r.State → Prop) : Prop where
  twin : Program C.link (pair I J) L r.start.program r.start.program
  init : plain (tree r.start.program)
  hold : ∀ u x, D u → S x → M (r.boot (u,x))
  paid : Paid C j L M H A r.pull

def Open (C : Machine K) (j : ℕ) (I : Link U U) (D : U → Prop)
    (J : Link X X) (S : X → Prop) (H : Link Y Y) (A : Y → Prop)
    (r : Reader K U X Y t) := ∃ L M, Bound C j I D J S H A r L M

theorem Bound.chain {r : Reader K U X Y t} {L : Link r.State r.State} {M : r.State → Prop}
    {s : Reader K U r.State Z u} {N : Link s.State s.State} {O : s.State → Prop}
    (hr : Bound C j I D J S H A r L M) (hs : Bound C j I D L M W B s N O) :
    Bound C j I D J S W B (r.add s) N O :=
  ⟨.seq (.pair (.atom .fst) hr.twin) hs.twin, cat (fork rfl hr.init) hs.init,
    fun u x hu hx => hs.hold u _ hu (hr.hold u x hu hx),hs.paid⟩

theorem Open.cap {r : Reader K U X Y t} (hr : Open C j I D J S H A r) (ht : t ≤ u) :
    Open C j I D J S H A (r.cap ht) := by
  obtain ⟨L,M,hm⟩ := hr
  exact ⟨L,M,hm.twin,hm.init,hm.hold,hm.paid⟩

abbrev tok (G : Link V V) : Link (Tok V) (Tok V) := pair same G
abbrev note (G : Link V V) (E : Link Q Q) : Link (Note V Q) (Note V Q) :=
  pair (tok G) (opt E)

def Any (_ : X) := True
def Tab (F : Q → Prop) (x : Note V Q) := ∀ z, x.2 = some z → F z

structure Access (C : Machine K) (j : ℕ) (I : Link U U) (D : U → Prop)
    (T : Link P P) (R : P → Prop) (G : Link V V) (E : Link Q Q) (F : Q → Prop)
    (o : Port K U P V Q ε ρ) : Prop where
  twin : Twin.Records.WLMI.Flow.Port C.link I T G E o o
  site : plain (tree o.site.code.program)
  init : plain (tree o.new.program)
  test : plain (tree o.check.program)
  edit : plain (tree o.zap.program)
  fresh : ∀ u, D u → R (o.fresh u)
  drop : ∀ y v, R y → R (o.drop (y,v))
  look : ∀ y v z, R y → F z → C.safe j (tree o.look.program)
    ((pair T (pair G E)).repr (y,v,z))

structure Device (C : Machine K) (j : ℕ) (I : Link U U) (D : U → Prop)
    (G : Link V V) (E : Link Q Q) (F : Q → Prop) (m : Batch.Press K U V Q b ρ) : Prop where
  twin : Twin.Records.WLMI.Flow.Batch.Press C.link I G E m m
  work : ∀ x y, D x → C.safe j (tree m.code.program)
    ((pair I (vec (Fin b) G)).repr (x,y))
  data : ∀ x y, D x → ∀ i, F (m.transform (x,y) i)

def Piped (C : Machine K) (j : ℕ) (I : Link U U) (D : U → Prop)
    (G : Link V V) (r : Line K U V ε h) :=
  ∀ {X : Type} {J : Link X X} {S : X → Prop} {p : Pull K X (Tok V)},
    Paid C j J S (tok G) Any p → Open C j I D J S (tok G) Any (r.run p)

end WLMI.ThreadBits.Readers
end
