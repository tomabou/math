import GMP.Near.Registry.Build
import GMP.Near.Third.Agreement

/-! # From the inverse array to a charged third-point lookup -/

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed

variable {k cap w i j d q r : ℕ} {M : Markers.Table} {X : Tools}

open GMP.Near.Third (lookup Book)

variable {s : Sparse} {x : Registry.Input} {y : Data}


def book (cap d : ℕ) (y : Data) : Third.Book := ((cap,d),y.2)

theorem direct (hq : q < cap) :
    Third.lookup (book cap d y) q = Index.find y.2 cap d q := by
  simp [book,Third.lookup,Third.seek,hq,Index.find,office,Nat.mul_comm cap]

theorem listed (ok : Ready x y) (hd : d ≤ x.2.1.2.1)
    (hr : r < 2*x.2.1.2.2) (e : load y.1 (office (2*x.2.1.2.2) d r) = q) :
    Third.lookup (book x.2.1.1 d y) q ≠ 0 := by
  have hq : q < x.2.1.1 := by
    rw [← e]
    exact ok.small _ (Anchors.inside (Nat.lt_succ_of_le hd) hr)
  rw [direct hq]
  exact Index.found ok.exactAt hd hr e

theorem sound (ok : Ready x y)
    (ne : Third.lookup (book x.2.1.1 d y) q ≠ 0) :
    ∃ r < 2*x.2.1.2.2, Third.lookup (book x.2.1.1 d y) q = r+1 ∧
      load y.1 (office (2*x.2.1.2.2) d r) = q := by
  have lt : q < x.2.1.1 := by
    by_contra h
    exact ne (by simp [Third.lookup,Third.seek,book,h])
  rw [direct lt] at ne ⊢
  exact Index.decode ok.exactAt ok.small lt ne

end GMP.Near.Registry

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get


noncomputable def demand (B : h.Bag) (R : ℕ → Node n m) (L : Library) (d : ℕ) :=
  (B.demand d).image (fun i => num (Boundary.names h R L i))

theorem existsIn (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (p : Boundary.Prepared h R L M) {y : Near.Registry.Data}
    (ok : Ready (source h M out ℓ.time) y) (hd : d ≤ k) :
    ∀ x ∈ demand B R L d,
      Near.Third.lookup (Near.Registry.book (Tree.capacity n m) d y) x ≠ 0 := by
  intro x hx
  obtain ⟨i,w,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,e⟩ := covers flight log p ok.listed hd w
  exact Near.Registry.listed ok hd hr e

end EntryList
end GMP.Panels.FrozenChart

/-! # Mounting actual extra ranks together with the pivot profiles -/

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed

variable {k cap w i j d q r : ℕ} {M : Markers.Table} {X : Tools}

open GMP.Near.Pivots (Bundle Source days lane Origin)
open GMP.Near.Replay (Ranks)
open GMP.Panels.FrozenChart


abbrev Layer := Pivots.Source × Candidates

def size (x : Layer) := 2*days x.1
def profile (z : Layer × ℕ) :=
  let i := office (size z.1) (lane z.1.1) z.2
  let u := load z.1.2 i
  let w := Near.Contact.asWords (z.1.1.1.1,u,0)
  Near.Contact.ranked (z.1.1.1.2.2,w)

def sizeCode : Formula Bit size := by fixed_formula
def profileCode : Formula Bit profile := by
  fixed_formula [Near.Contact.asWordsCode,Near.Contact.rankedCode]

def profiles := Fixed.table sizeCode profileCode (0,0,0,0)
def install (x : Layer) := Cost.bind (profiles x) fun r => Pivots.mount (x.1,r)

theorem checkedProfiles : Checked Bit (fun x => keep x (profiles x)) :=
  checkedTable _ _ _

theorem checkedInstall : Checked Bit (fun x => keep x (install x)) := by
  have pre : Move Bit (fun z : Layer × Ranks => (z.1.2,z.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : Candidates × Pivots.Source × Bundle =>
      ((z.2.1,z.1),z.2.2)) := by certify_cost
  exact .pipe checkedProfiles (.output (.input pre (.frame Pivots.checkedMount)) post)

def Installed (x : Layer) (p : Bundle) :=
  ∃ r, Fixed.Exact (size x) (fun i => profile (x,i)) r ∧ Pivots.Mounted x.1 r p

attribute [local irreducible] Pivots.mount

theorem install_spec : ∃ C : ℕ, ∀ x : Layer, Installed x (install x).1 ∧
    (install x).2 ≤ C*(days x.1+1)^3 := by
  obtain ⟨A,t⟩ := Fixed.table_spec sizeCode profileCode (0,0,0,0)
  obtain ⟨B,b⟩ := Pivots.mount_spec
  refine ⟨2*A+B+1,?_⟩
  intro x
  obtain ⟨e,cost⟩ := t x
  obtain ⟨m,fee⟩ := b x.1 (profiles x).1
  change (profiles x).2 ≤ A*(size x+1) at cost
  have le : days x.1+1 ≤ (days x.1+1)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < days x.1+1 by omega) (by decide : 1 ≤ 3)
  have := cost.trans (Nat.mul_le_mul_left A (show size x+1 ≤ 2*(days x.1+1)^3 by
    unfold size
    omega))
  simp only [install,Cost.bind,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_comm 2 A,Nat.mul_assoc A]
  exact ⟨⟨_,e,m⟩,by omega⟩

theorem Installed.profile {x : Layer} {p : Bundle} (m : Installed x p) (hi : i < size x) :
    Replay.extra p.1.1 i =
      InitialRank.extra x.1.1.2.2 x.1.1.1 (load x.2 (office (size x) (lane x.1) i)) := by
  obtain ⟨r,e,b⟩ := m
  rw [Replay.extra,b.records.extra,Short.pos]
  change r[i]?.getD _ = _
  rw [e.cell _ hi]
  rfl

theorem Installed.time {x : Layer} {p : Bundle} (m : Installed x p) :
    p.1.1.1 = days x.1 := by
  obtain ⟨_,_,w⟩ := m
  exact w.days_eq

end GMP.Near.Registry

/-! # Installed profiles represent the exact third ranks -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get

open GMP.Near.Pivots (Bundle Mounted)
variable {p p' : Bundle} {P : Tour.Points} {u v : Near.Registry.Data}
    {T' : h.Itinerary} {B' : h.Bag} {ℓ' : Tracks.Ledger G} {out' : Axis.Tape}


def At (h : FrozenChart G s t k a) (P : Tour.Points) (out : Axis.Tape) (w d : ℕ)
    (u : Near.Registry.Data) (p : Bundle) :=
  Installed (h.thinSource P out w d,u.1) p

theorem At.time (m : At h P out w d u p) : p.1.1.1 = w := Installed.time m

theorem At.tape (m : At h P out ℓ.time d u p)
    (base : ThinBase h P d) (f : T.Travels ε B ℓ) (l : T.Recorded ℓ.time out) :
    ∃ z, T.Tape ε B ℓ P d out z p := by
  obtain ⟨z,_,mount⟩ := m
  exact ⟨z,base,f,l,mount⟩

attribute [local irreducible] InitialRank.extra Near.Replay.extra

theorem At.rank (m : At h P out w d u p) (hi : i < 2*w) :
    Near.Replay.extra p.1.1 i = InitialRank.extra P n (load u.1 (row w d i)) :=
  Installed.profile (x := (h.thinSource P out w d,u.1)) (p := p) (i := i) m hi

theorem At.extra (mounted : At h P out w d u p) (r : Ready (source h M out w) u) :
    InitialRank.Extra P n p.1.1 (Near.Registry.book (Tree.capacity n m) d u) := by
  intro q nq
  obtain ⟨i,hi,e,v⟩ := Near.Registry.sound (d := d) (q := q) r nq
  change Near.Third.lookup (Near.Registry.book (Tree.capacity n m) d u) q = i+1 at e
  change load u.1 (row w d i) = q at v
  change i < 2*w at hi
  rw [e,mounted.time,Nat.add_sub_cancel,mounted.rank hi,v]
  exact ⟨hi,rfl⟩

def face (p : Bundle) (b : Bool) (i : ℕ) :=
  if b then Near.Replay.bot p.1.1 i else Near.Replay.top p.1.1 i

theorem At.entry (m : At h P out w d u p) (hj : j < w) (β : Fin 2) (b : Bool) :
    face p b (Near.Replay.slot j β) =
      (Near.Pivots.inspect (h.thinOrigin P,b,Near.Pivots.rank d b,
        Axis.atSide (if b then (Axis.lookup (out,k+1,j,d)).2 else
          (Axis.lookup (out,k+1,j,d)).1) β)).2 := by
  obtain ⟨a,_,m⟩ := m
  have i := Near.Replay.slot_lt hj β
  have one : ∀ b, face p b (Near.Replay.slot j β) =
      (Near.Pivots.token (Near.Pivots.side (Near.Pivots.lines p) b)
         (Near.Replay.slot j β)).2 := by
    intro b
    cases b
    · exact m.records.top _ i
    exact m.records.bot _ i
  rw [one,m.log.saved b j hj β]
  rfl

end EntryList
end GMP.Panels.FrozenChart

/-! # Every rebuilt sheet extends the complete preceding sheet -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get

open GMP.Near.Pivots (Bundle Mounted)
variable {p p' : Bundle} {P : Tour.Points} {u v : Near.Registry.Data}
    {T' : h.Itinerary} {B' : h.Bag} {ℓ' : Tracks.Ledger G} {out' : Axis.Tape}


attribute [local irreducible] InitialRank.extra Near.Replay.extra Near.Replay.top Near.Replay.bot

structure Extends (T T' : h.Itinerary) (w w' : ℕ) (out out' : Axis.Tape) : Prop where
  le : w ≤ w'
  spot : ∀ j < w, T.spot j = T'.spot j
  rows : ∀ j < w, T.rows j = T'.rows j
  cell : ∀ j < w, ∀ d < k+1, Axis.lookup (out,k+1,j,d) = Axis.lookup (out',k+1,j,d)

theorem prefix_of (f : T.Travels ε B ℓ) (l : T.Recorded ℓ.time out)
    (g : T'.Travels ε B' ℓ') (l' : T'.Recorded ℓ'.time out')
    (a : Ready (source h M out ℓ.time) u) (b : Ready (source h M out' ℓ'.time) v)
    (old : At h P out ℓ.time d u p) (now : At h P out' ℓ'.time d v p')
    (hd : d ≤ k) (e : Extends T T' ℓ.time ℓ'.time out out') :
    Near.Replay.Prefix p.1.1 p'.1.1 := by
  have same : ∀ i < 2*p.1.1.1, ∀ b, face p b i = face p' b i := by
    rw [old.time]
    intro i hi c
    obtain ⟨j,hj,β,rfl⟩ := Near.Pivots.slot_split hi
    rw [old.entry hj,now.entry (hj.trans_le e.le),e.cell j hj d (Nat.lt_succ_of_le hd)]
  refine ⟨by rw [old.time,now.time]; exact e.le,fun i hi => same i hi false,
    fun i hi => same i hi true,?_⟩
  rw [old.time]
  intro i hi
  rw [old.rank hi,now.rank (hi.trans_le (Nat.mul_le_mul_left 2 e.le))]
  obtain ⟨j,hj,β,rfl⟩ := Near.Pivots.slot_split hi
  rw [agree f l g l' a.listed b.listed hd hj (hj.trans_le e.le) (e.spot j hj) (e.rows j hj)]

end EntryList
end GMP.Panels.FrozenChart
