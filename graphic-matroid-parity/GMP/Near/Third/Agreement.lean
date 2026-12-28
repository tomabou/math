import GMP.Near.Pivots.Opposite
import GMP.Near.Third.Physical
import GMP.Common.ThirdPoint

/-! # Reading two upper columns when the lower row is a path -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed


open GMP.Near.Third (lookup)

variable {page : Third.Book} {S : Finset ℕ} {q : Near.Contact.Pair}
  {g : ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ}


def names (s : Tilt) : Near.Contact.Pair :=
  if s.1 then takeTwo (Cords.sign (true,s.2.2)) else (0,0)

def namesCode : Formula Bit names := by fixed_formula [pairCode,Cords.signCode]

def terms (z : Tilt × Tilt) : Third.Quad := (names z.1,names z.2)

def termsCode : Formula Bit terms := by fixed_formula [namesCode]

theorem flip (odd : forward d = false) : decide ((d+1)%2=0) = true := by
  simp only [forward,decide_eq_false_iff_not] at odd
  exact decide_eq_true (by omega)

theorem upper_eq (n : ℕ) (odd : forward d = false) (s : Tilt) :
    upperWords n d s = Near.Contact.edgeWords n (names s) := by
  unfold upperWords names
  split
  · rw [lowerWords,flip odd]
    exact aligned n (Cords.same _ _)
  rfl

noncomputable def mass (c : Column h.Badge) : SignalSpace n m :=
  if c.1 then h.stencil (h.upperPort c.2) else 0

def nameOK (h : FrozenChart G s t k a) (i : ℕ) := h.emptyBag.Labels (true,i)

theorem nil (h : FrozenChart G s t k a) : nameOK h 0 := ⟨.inl rfl⟩

structure Enumerates (q : Near.Contact.Pair) (c : Column h.Badge) : Prop where
  left : nameOK h q.1
  right : nameOK h q.2
  shows : mass c = h.readUnits q

theorem enumerates (lib : Trail.Valid h L) (odd : forward d = false)
    (send : Sending B ε d c₁ s₁) : Enumerates (names s₁) c₁ := by
  unfold names
  rw [send.1]
  split
  next go =>
    have p := send.2 go
    have q := p.toShown.carries lib (B.known p.live) p.grade (by omega)
    rw [flip odd] at q
    have u := Cords.same true s₁.2.2
    have step {t : Ticket} (a : h.emptyBag.Labels t) (eq : t.1 = true) : nameOK h t.2 := by
      obtain ⟨b,i⟩ := t
      change b = true at eq
      subst b
      exact a
    refine ⟨step q.left u.1,step q.right u.2,?_⟩
    rw [mass,ite_eq_left go]
    exact q.value
  next no =>
    refine ⟨nil h,nil h,?_⟩
    rw [mass,ite_eq_right no]
    exact h.shows_nil.value

end InitialRank
end GMP.Panels.FrozenChart

/-! # The support lemma applies to the current virtual columns -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed


open GMP.Near.Third (lookup)

variable {page : Third.Book} {S : Finset ℕ} {q : Near.Contact.Pair}
  {g : ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ}


theorem exists_slot (u : nameOK h a₁) (v : nameOK h a₂)
    (w : nameOK h b₁) (z : nameOK h b₂) {x : ℕ} (pos : x ≠ 0)
    (hit : Third.hit x a₁ + Third.hit x a₂ + (Third.hit x b₁ + Third.hit x b₂) ≠ 0) :
    ∃ y : Node n m, num y = x := by
  have one {j : ℕ} (mem : nameOK h j) (eq : x = j) :
      ∃ y : Node n m, num y = x := by
    rcases mem.correct with e|⟨y,e,_⟩
    · exact (pos (eq.trans e)).elim
    exact ⟨y,e.trans eq.symm⟩
  by_cases a : x = a₁
  · exact one u a
  by_cases b : x = a₂
  · exact one v b
  by_cases c : x = b₁
  · exact one w c
  by_cases d : x = b₂
  · exact one z d
  exact (hit (by simp [Third.hit,a,b,c,d])).elim

theorem covered (u : Enumerates (a₁,a₂) c₁) (v : Enumerates (b₁,b₂) c₂)
    (table : ∀ x ∈ S, g x ≠ 0) (bound : h.ThirdPoint S (mass c₁ + mass c₂)) :
    Third.Covers g a₁ a₂ b₁ b₂ := by
  obtain ⟨i,j,l,_,_,_,avail,eq⟩ := bound
  refine ⟨i,j,l,avail.imp_right (table _),?_⟩
  intro x pos e
  obtain ⟨y,rfl⟩ := exists_slot u.left u.right v.left v.right pos e
  rw [u.shows,v.shows] at eq
  have at_y := congrFun eq y
  have old : (h.readUnits (a₁,a₂) + h.readUnits (b₁,b₂)) y ≠ 0 := by
    simpa only [readUnits,Pi.add_apply,unitOf,Third.hit,eq_comm] using e
  by_contra! no
  exact old (at_y.trans (by simp [unitOf,Ne.symm no.1,Ne.symm no.2.1,Ne.symm no.2.2]))

theorem valid (lib : Trail.Valid h L) (odd : forward d = false)
    (l : Sending B ε d c₁ s₁) (r : Sending B ε d c₂ s₂)
    (table : ∀ x ∈ S, lookup page x ≠ 0) (bound : h.ThirdPoint S (mass c₁ + mass c₂)) :
    Third.Valid (lookup page) (nameOK h) (terms (s₁,s₂)) (Third.run (page,terms (s₁,s₂))) := by
  have u := enumerates lib odd l
  have v := enumerates lib odd r
  have c := covered u v table bound
  exact Third.valid c u.left u.right v.left v.right (nil h)

end InitialRank
end GMP.Panels.FrozenChart

/-! # The third term contributes exactly one old-tour comparison -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed


open GMP.Near.Third (lookup)

variable {page : Third.Book} {S : Finset ℕ} {q : Near.Contact.Pair}
  {g : ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ}


def incidence (P : Tour.Points) (n : ℕ) (w : Near.Contact.Words) (i : ℕ) :=
  Cords.touch (Tour.rankAt P) w (Near.Contact.edgeWords n (i,0))

theorem vacant (P : Tour.Points) (n : ℕ) (w : Near.Contact.Words) :
    incidence P n w 0 = 0 := Cords.padded n

theorem sum_eq (P : Tour.Points) (n : ℕ) (w : Near.Contact.Words)
    (q : Near.Contact.Pair) :
    Cords.touch (Tour.rankAt P) w (Near.Contact.edgeWords n q) =
      incidence P n w q.1 + incidence P n w q.2 := by
  rw [Cords.split_edges,incidence,incidence,Cords.split_edges,Cords.split_edges]
  simp only [Near.Contact.edgeWords,show Near.Contact.token n 0 = (n,n) from rfl,
    Cords.values,Cords.zero_right,add_zero]

theorem total_eq (P : Tour.Points) (n : ℕ) (odd : forward d = false)
    (w : Units) (s₁ s₂ : Tilt) :
    initialPair P n d w s₁ s₂ =
      Third.total (incidence P n (lowerWords n d w)) (terms (s₁,s₂)) := by
  rw [initialPair,upper_eq n odd,upper_eq n odd,Cords.split_columns,sum_eq,sum_eq]
  rfl

def extra (P : Tour.Points) (n i : ℕ) :=
  Near.Contact.ranked (P,Near.Contact.edgeWords n (i,0))

def Extra (P : Tour.Points) (n : ℕ) (p : Replay.Sheet) (v : Third.Book) :=
  ∀ i, lookup v i ≠ 0 → lookup v i ≤ 2*p.1 ∧ Replay.extra p (lookup v i-1) = extra P n i

def number (v : Third.Book) (i : ℕ) := if i = 0 then 0 else lookup v i

theorem extra_eq {p : Replay.Sheet} (s : Extra P n p page) {i}
    (a : i = 0 ∨ lookup page i ≠ 0) (w : Near.Contact.Words) :
    number page i ≤ 2*p.1 ∧
      Replay.bonus p (Near.Contact.ranked (P,w)) (number page i) = incidence P n w i := by
  by_cases v : i = 0
  · rw [v,number,ite_eq_left rfl,Replay.bonus,ite_eq_left rfl,vacant]
    exact ⟨Nat.zero_le _,rfl⟩
  have pos := a.resolve_left v
  obtain ⟨le,eq⟩ := s i pos
  rw [number,ite_eq_right v,Replay.bonus,ite_eq_right pos,ite_eq_left le,eq]
  exact ⟨le,rfl⟩

end InitialRank
end GMP.Panels.FrozenChart

/-! # The actual column descriptor and numerical copy parameter -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed


open GMP.Near.Third (lookup)

variable {page : Third.Book} {S : Finset ℕ} {q : Near.Contact.Pair}
  {g : ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ}


abbrev Command := Near.Contact.Request × ℕ
abbrev Input := Third.Book × ℕ × ℕ × Tilt × Tilt

def backward (z : Third.Book × ℕ × Tilt × Tilt) : Command :=
  let xs := terms z.2.2
  let y := Third.answer (z.1,xs)
  ((z.2.1,y.1,((0,0),0,0),(0,0),0,0),y.2)

def compute (z : Input) : Command :=
  if z.2.2.1%2 = 0 then (direct z.2,0) else backward (z.1,z.2.2)

def backwardCode : Formula Bit backward := by fixed_formula [termsCode,Third.answerCode]
def computeCode : Formula Bit compute := by fixed_formula [directCode,backwardCode]

structure Agreement (h : FrozenChart G s t k a) (R : Array Tree.Row) (P : Tour.Points)
    (p : Replay.Sheet) (d : ℕ) (s₁ s₂ : Tilt) (o : Command) : Prop where
  offered : Near.Contact.Offered (forward d) n m (k+1) R o.1
  number : o.1.1 = d
  small : o.2 < Replay.span p.1
  separated : ∀ {f : h.Badge} {v : Axis.Face}, Shown true f v → h.allocatedRow f.row →
    h.rank f.row = d → Near.Contact.Separated (forward d) false n (face (n,d,v.2)) o.1
  equality : ∀ {a : Near.Contact.Terrain}, a.1.1.1 = n → a.2.2 = P → ∀ v : Units,
    Replay.flag (Short.rawBit false (baseRanks P n d v)
      (Near.Contact.columnRanks (forward d) (a,o.1))) +
      Replay.bonus p (baseRanks P n d v) o.2 = initialPair P n d v s₁ s₂

theorem forward_ok (lib : Trail.Valid h L) (l : Sending B ε d c₁ s₁)
    (r : Sending B ε d c₂ s₂) (hd : d < k+1) (even : forward d = true) (p : Replay.Sheet) :
    Agreement h R P p d s₁ s₂ (compute (page,n,d,s₁,s₂)) := by
  rw [compute,ite_eq_left (of_decide_eq_true even)]
  constructor
  · rw [even]
    exact offered lib l r hd
  · rfl
  · unfold Replay.span
    dsimp only
    omega
  · intro f v _ _ _ no
    exact (Bool.false_ne_true (no.symm.trans even)).elim
  intro a _ hp v
  rw [even]
  exact direct_eq hp _ _ _ _

end InitialRank
end GMP.Panels.FrozenChart

/-! # Exact agreement in either orientation -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed


open GMP.Near.Third (lookup)

variable {page : Third.Book} {S : Finset ℕ} {q : Near.Contact.Pair}
  {g : ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ}


def describe (page : Third.Book) (d : ℕ) (w : Third.Triple) : Command :=
  ((d,w.1,((0,0),0,0),(0,0),0,0),number page w.2)

theorem backward_ok {p : Replay.Sheet} {w : Third.Triple}
    (basis : Tree.Chart G s R) (lib : Trail.Valid h L)
    (hd : d < k+1) (od : forward d = false) (ex : Extra P n p page)
    (ok : Third.Valid (lookup page) (nameOK h) (terms (s₁,s₂)) w) :
    Agreement h R P p d s₁ s₂ (describe page d w) := by
  constructor
  · rw [od]
    exact ⟨hd,point basis ok.left rfl,point basis ok.right rfl⟩
  · rfl
  · have le := (extra_eq ex ok.known (Cords.empty n)).1
    change number page w.2 < 28*p.1+2
    omega
  · intro f v data ready level _ _
    exact away (v₁ := v) lib data ready level od ok.left ok.right
  intro a hn hp v
  have e := (extra_eq ex ok.known (lowerWords n d v)).2
  rw [od,raw_eq,Near.Contact.columnRanks,ite_eq_right Bool.false_ne_true,hn,hp]
  change Short.raw false (baseRanks P n d v)
    (Near.Contact.columns (P,Near.Contact.padded n (Near.Contact.edgeWords n w.1))) +
    Replay.bonus p (baseRanks P n d v) (number page w.2) = _
  rw [baseRanks,Near.Contact.raw,Near.Contact.padded,Cords.split_columns,Cords.padded,
    add_zero,sum_eq,e,total_eq P n od]
  exact ok.eq _ (vacant _ _ _)

theorem compute_ok {p : Replay.Sheet} (basis : Tree.Chart G s R) (lib : Trail.Valid h L)
    (l : Sending B ε d c₁ s₁) (r : Sending B ε d c₂ s₂) (hd : d < k+1)
    (ex : Extra P n p page) (table : ∀ x ∈ S, lookup page x ≠ 0)
    (bound : h.ThirdPoint S (mass c₁ + mass c₂)) :
    Agreement h R P p d s₁ s₂ (compute (page,n,d,s₁,s₂)) := by
  cases od : forward d
  · rw [compute,ite_eq_right (of_decide_eq_false od)]
    exact backward_ok basis lib hd od ex (valid lib od l r table bound)
  exact forward_ok lib l r hd od p

end InitialRank
end GMP.Panels.FrozenChart
