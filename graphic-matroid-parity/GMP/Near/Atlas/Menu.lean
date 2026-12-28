import GMP.Near.Atlas.Ready

/-! # Simultaneous borrowing of the deck and the two face dictionaries -/

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}

open GMP.Near.Replay.Borrow (Storage read read_spec checkedRead)

variable {X Y : Type} {p : Bundle × X → Run Y}


abbrev Inner (X : Type) := Pair × Deck × X
abbrev Mid (X : Type) := Deck × Storage Pair × ℕ × X
abbrev Job (X : Type) := Store × ℕ × X

def inner (p : Bundle × X → Run Y) (z : Inner X) := p ((z.2.1,z.1),z.2.2)
def mid (p : Bundle × X → Run Y) (z : Mid X) :=
  read (inner p) (z.2.1,z.2.2.1,z.1,z.2.2.2)
def borrow (p : Bundle × X → Run Y) (z : Job X) :=
  read (mid p) (z.1.1,z.2.1,z.1.2.1,z.2)

theorem checkedInner (h : Checked Bit (fun z => keep z (p z))) :
    Checked Bit (fun z => keep z (inner p z)) := by
  have pre : Move Bit (fun z : Inner X => ((z.2.1,z.1),z.2.2)) := by certify_cost
  have post : Move Bit (fun z : Bundle × X => (z.1.2,z.1.1,z.2)) := by certify_cost
  have res := Checked.output (.input pre h) (.split post .arg)
  exact res

theorem checkedMid (h : Checked Bit (fun z => keep z (p z))) :
    Checked Bit (fun z => keep z (mid p z)) := by
  have pre : Move Bit (fun z : Mid X => (z.2.1,z.2.2.1,z.1,z.2.2.2)) := by certify_cost
  have post : Move Bit (fun z : Replay.Borrow.Input Pair (Deck × X) =>
      (z.2.2.1,z.1,z.2.1,z.2.2.2)) := by certify_cost
  have res := Checked.output (.input pre (checkedRead pairCell (checkedInner h))) (.split post .arg)
  exact res

theorem checkedBorrow (h : Checked Bit (fun z => keep z (p z))) :
    Checked Bit (fun z => keep z (borrow p z)) := by
  have pre : Move Bit (fun z : Job X => (z.1.2.2,z.1.1,z.2.1,z.1.2.1,z.2)) :=
    by certify_cost
  exact checkedFocus pre (w := fun z => ((z.2.1,z.2.2.2.1,z.1),z.2.2.2.2))
    (by certify_cost) (fun _ => rfl) (checkedRead Replay.deckCell (checkedMid h))

theorem borrow_spec (p : Bundle × X → Run Y) (z : Job X) :
    let y := p (fetch z.1 z.2.1,z.2.2)
    (borrow p z).1 = y.1 ∧ (borrow p z).2 ≤ y.2+24 := by
  obtain ⟨a,b⟩ := read_spec (mid p) (z.1.1,z.2.1,z.1.2.1,z.2)
  obtain ⟨c,d⟩ := read_spec (inner p)
    (z.1.2.1,z.2.1,Replay.Borrow.fetch z.1.1 z.2.1,z.2.2)
  exact ⟨a.trans c,b.trans (Nat.add_le_add_right d 12)⟩

end GMP.Near.Atlas

/-! # Direct matrix entry and paired query codes from the same live tape -/

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}

open GMP.Near.Pivots (Visit Message)
abbrev Desk := Store × Origin


def single (z : Desk × Visit) :=
  borrow Pivots.inspectPair (z.1.1,z.2.1,z.1.2,z.2)
def double (z : Desk × Message) :=
  borrow Pivots.askPair (z.1.1,z.2.1,z.1.2,z.2)

attribute [local irreducible] borrow Pivots.inspectPair Pivots.askPair

theorem checkedSingle : Checked Bit (fun z => keep z (single z)) := by
  have pre : Move Bit (fun z : Desk × Visit => (z.1.1,z.2.1,z.1.2,z.2)) := by certify_cost
  have post : Move Bit (fun z : Job (Origin × Visit) => ((z.1,z.2.2.1),z.2.2.2)) :=
    by certify_cost
  exact Checked.output (.input pre (checkedBorrow Pivots.checkedInspect)) (.split post .arg)

theorem checkedDouble : Checked Bit (fun z => keep z (double z)) := by
  have pre : Move Bit (fun z : Desk × Message => (z.1.1,z.2.1,z.1.2,z.2)) := by certify_cost
  have post : Move Bit (fun z : Job (Origin × Message) => ((z.1,z.2.2.1),z.2.2.2)) :=
    by certify_cost
  exact Checked.output (.input pre (checkedBorrow Pivots.checkedChoose)) (.split post .arg)

def fee (w : ℕ) := Time.width (24*w)+1

end GMP.Near.Atlas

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

open GMP.Near.Atlas (Store Built fetch)
variable {q q' : Store} {E₀ : h.Printer}


open GMP.Near.Atlas (single double fee)
open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

attribute [local irreducible] Near.Pivots.inspectPair Near.Pivots.askPair

theorem single_spec : ∃ C : ℕ,
    ∀ {n m k d : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {B : h.Bag} {P : Tour.Points} {T : h.Itinerary}
    {ε : Bool} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {M : Near.Markers.Table} {q : Store}
    {e f : h.Badge} {v₁ v₂ : Axis.Face},
    Primed h M P out ℓ.time q → ThinBase h P d →
    T.Travels ε B ℓ → T.Recorded ℓ.time out →
    Attends B ε (d+1) false e v₁ → Attends B ε d true f v₂ →
    let z := Near.Atlas.single ((q,h.thinOrigin P),d,v₁,v₂)
    z.1 = B.table (h.upperPort e) (h.lowerPort f) ∧ z.2 ≤ C*fee ℓ.time := by
  obtain ⟨A,run⟩ := Itinerary.Tape.single
  refine ⟨A+24,?_⟩
  intro n m k d G s t a h B P T ε ℓ out M q e f v₁ v₂ ok base flight log l r
  obtain ⟨_,rec⟩ := (ok.atLevel (Nat.le_of_lt_succ base.bound)).tape base flight log
  obtain ⟨eq,cost⟩ := run rec l r
  obtain ⟨hit,fee⟩ := Near.Atlas.borrow_spec Near.Pivots.inspectPair
    (q,d,h.thinOrigin P,d,v₁,v₂)
  rw [Near.Replay.access,Near.Replay.height,Near.Replay.width,rec.size_eq] at cost
  refine ⟨hit.trans eq,(fee.trans (Nat.add_le_add_right cost 24)).trans ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

theorem double_spec : ∃ C : ℕ,
    ∀ {n m k d : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {B : h.Bag} {P : Tour.Points} {T : h.Itinerary}
    {ε : Bool} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {M : Near.Markers.Table} {q : Store}
    {c₁ c₂ : Column h.Badge} {s₁ s₂ : Tilt} {ρ j : ℕ},
    Primed h M P out ℓ.time q → ThinBase h P d →
    T.Travels ε B ℓ → T.Recorded ℓ.time out →
    Sending B ε d c₁ s₁ → Sending B ε d c₂ s₂ → ρ < Near.Replay.span ℓ.time →
    let z := Near.Atlas.double ((q,h.thinOrigin P),d,(s₁,s₂),ρ,j)
    Near.Pivots.Reply (T.sequence ε d) (Near.Atlas.fetch q d) c₁ c₂ ρ j z.1 ∧
      z.2 ≤ C*fee ℓ.time := by
  obtain ⟨A,run⟩ := Itinerary.Tape.double
  refine ⟨A+24,?_⟩
  intro n m k d G s t a h B P T ε ℓ out M q c₁ c₂ s₁ s₂ ρ j ok base flight log l r small
  obtain ⟨_,rec⟩ := (ok.atLevel (Nat.le_of_lt_succ base.bound)).tape base flight log
  obtain ⟨eq,cost⟩ := run rec l r small
  obtain ⟨hit,fee⟩ := Near.Atlas.borrow_spec Near.Pivots.askPair
    (q,d,h.thinOrigin P,d,(s₁,s₂),ρ,j)
  rw [Near.Replay.access,Near.Replay.height,Near.Replay.width,rec.size_eq] at cost
  refine ⟨hit.symm ▸ eq,(fee.trans (Nat.add_le_add_right cost 24)).trans ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

end EntryList
end GMP.Panels.FrozenChart

/-! # The shared numerical menu for either orientation -/

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}


def deck (k : ℕ) (q : Store) (d : ℕ) := Replay.Borrow.fetch q.1 (min d k)
def menu (k : ℕ) (s : Near.Source 4) (w : ℕ) (q : Store) :=
  Replay.menu s w (deck k q)

theorem deck_eq {q : Store} (hd : d ≤ k) : deck k q d = (fetch q d).1 := by
  rw [deck,min_eq_left hd]
  rfl

variable {A : Type} {r : A × ℕ → ℕ}

def ports (access : Bins.Access (Replay.State A)) (filter : Filter.Pack (Replay.State A))
    (region : Formula Bit r) : Engine.Ports (Replay.State A) :=
  ⟨access,Replay.picker region,Replay.gate region,filter⟩

end GMP.Near.Atlas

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

open GMP.Near.Atlas (Store Built fetch)
variable {q q' : Store} {E₀ : h.Printer}


open GMP.Near.Atlas (deck)
variable {s₀' : Near.Source 4} {r₀ : Near.Aggregate.Axes}

theorem Primed.date (ok : Primed h M P out w q) (d : ℕ) :
    Near.Replay.Ready (deck k q d) ∧ (deck k q d).1.1 = w := by
  have view := ok.atLevel (min_le_right d k)
  have e := view.time
  obtain ⟨_,_,mounted⟩ := view
  exact ⟨mounted.ready,e⟩

theorem Primed.registered (ok : Primed h M P out w q) (g : Near.Source 4) :
    Near.Replay.Registered g w (deck k q) :=
  ⟨fun _ _ => (ok.date _).1,fun _ _ => (ok.date _).2⟩

theorem Primed.compatible (ok : Primed h M P out w q) (g : Near.Source 4)
    (r : Near.Aggregate.Axes) : Near.Pure.Compatible g r (Near.Atlas.menu k g w q) :=
  (ok.registered g).compatible r

theorem Primed.advances (a : Primed h M P out ℓ.time q)
    (b : Primed h M P out' ℓ'.time q') (g : Near.Source 4)
    (f : T.Travels ε B ℓ) (f' : T'.Travels ε B' ℓ')
    (x : E₀.Trace T (ℓ.time*(k+1)) out) (y : E₀.Trace T' (ℓ'.time*(k+1)) out')
    (le : ℓ.time ≤ ℓ'.time) (spot : ∀ j < ℓ.time, T.spot j = T'.spot j)
    (rows : ∀ j < ℓ.time, T.rows j = T'.rows j) :
    Near.Pure.Advances g (Near.Atlas.menu k g ℓ.time q) (Near.Atlas.menu k g ℓ'.time q') :=
  (a.registered g).advances le (fun i _ =>
    primed_prefix f f' x y le spot rows a b (min_le_right (Near.row g i).1 k))

end EntryList
end GMP.Panels.FrozenChart
