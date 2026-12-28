import GMP.Near.Vista.Transfer

/-! # Agreement at all positions of the actual query rectangle -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Queries
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r y z : FrozenChart.Row n m} {f : Bool} {A : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points}
  {B : h.Bag} {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}
  {e : E} {Q : Bins.Snapshot E} {g : ℕ → Bool} {q : Tour.Quick.State}
  {x : Engine.Batch 4} {w : W} {d₀ : F.D} {y₀ : F.Y} {rank rot : ℕ → ℕ}

attribute [local irreducible] FrozenChart.pack


open GMP.Near.Tiny (val)
open GMP.Panels.FrozenChart.EntryList (first second left right)

variable {v : ShelfDay W F.D F.Y} {a₀ a₁ a₂ : Axis.Face}
    {b : Bool} {sel t₀ : ℕ} {D : Front (FrozenChart.Row n m)} {ban : Classes.Ban}


variable {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape}
  {o : InitialRank.Command} {z₀ : Near.Replay.Ranks} {p : Atlas.Store}
  {reply : Near.Aggregate.Choice} {r₀ : Near.Row 4}
  {M : Markers.Table} {π : ℕ → Node n m}

attribute [local irreducible] read inspect Filter.raw line arm currentAt
    Near.Contact.makeColumn Near.Contact.columnRanks Near.Short.rawBit


structure Reports (x : Engine.Batch 4) (Q : Bins.Snapshot E) (U : Short.Menu)
    (a : Engine.Prompt 4) (y : ℕ → Bool) : Prop where
  test : ∀ j, Owners.inside x.s a.1 j →
    let accepts := U.choose a.2.1 false a.2.2 j (Short.pos x.r.1 j)
    (accepts → y j = true) ∧ (Aggregate.available Q a.2.1.2 j → y j = true → accepts)
  pair : ∀ j, Owners.inside x.s a.1 j →
    U.positive (Aggregate.copy a.2.1 false) j (Short.pos x.r.1 j) ∨
    U.positive (Aggregate.copy a.2.1 true) j (Short.pos x.r.1 j)

theorem reports (shape : Stage.Valid f h A u c P S x.s x.r)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (rec : T.Tape true B ℓ P d out z₀ (Atlas.fetch p d))
    (msg : B.Inquiry true D r y sel ban) (grade : h.rank r = d+1)
    (side : f = InitialRank.forward d) (hd : d ≤ k)
    (off : (B.filterAt r y sel false).1 = false)
    (l : Shown false (h.token r) a₁) (rgt : Shown false (h.token y) a₂)
    (tx : InitialRank.Agreement h A P (Atlas.fetch p d).1.1 d
      (EntryList.send (B.purpose r y sel,a₁,a₂)).1 (EntryList.send (B.purpose r y sel,a₁,a₂)).2 o)
    (sent : Pivots.Reply (T.sequence true d) (Atlas.fetch p d)
      (EntryList.left h r (B.purpose r y sel)) (EntryList.right h y (B.purpose r y sel))
      o.2 j reply)
    (phys : Correct F B v q)
    (keep : ∀ z : FrozenChart.Row n m, Q.active z.val → g z.val = true)
    (live : ∀ z : FrozenChart.Row n m, g z.val = true → B.sense true z)
    (av : ∀ z : FrozenChart.Row n m, Aggregate.available Q j z.val ↔ Posts.Permitted D ban z) :
    Reports x Q (Atlas.menu k x.s ℓ.time p) (Tier.prompt f (u,c,P) o reply)
      (offer h B F v q g S r y sel a₁ a₂) := by
  have label : (Near.Contact.makeColumn f ((u,c,P),o.1)).1 = d :=
    (Near.Contact.column_number _ _ _).trans tx.number
  constructor
  · intro b hb
    let z : FrozenChart.Row n m := ⟨b,hb.1.trans_eq shape.size⟩
    have lev := hb.2.trans label
    have ass := (shape.level z hd).mp lev
    have low := Stage.shown lib stored ass.1
    have adj : h.rank r = h.rank z+1 := grade.trans (congrArg (·+1) ass.2.2.1.symm)
    have eq := agreement (z := z) shape lib stored rec msg grade side hd l rgt tx sent live lev
    obtain ⟨yes,a⟩ := provisional phys l rgt low msg.first msg.second adj msg.same (live z) eq
    refine ⟨yes,fun permit => a (active_now msg ?_ adj ass.2.1 off (keep _ permit.1))⟩
    exact (av z).mp (sent.ref ▸ (show Aggregate.available Q reply.2 z.val from permit))
  intro b hb
  have lev := hb.2.trans label
  change Replay.accepts (Replay.seen x.s (Atlas.deck k p) b)
    (Aggregate.copy reply false) (Short.pos x.r.1 b) ∨
    Replay.accepts (Replay.seen x.s (Atlas.deck k p) b)
    (Aggregate.copy reply true) (Short.pos x.r.1 b)
  rw [Replay.seen,lev,Atlas.deck_eq hd]
  exact sent.covered _

end GMP.Near.Vista

/-! # Complete local direct-query contract -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Queries
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r y z : FrozenChart.Row n m} {f : Bool} {A : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points}
  {B : h.Bag} {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}
  {e : E} {Q : Bins.Snapshot E} {g : ℕ → Bool} {q : Tour.Quick.State}
  {x : Engine.Batch 4} {w : W} {d₀ : F.D} {y₀ : F.Y} {rank rot : ℕ → ℕ}

attribute [local irreducible] FrozenChart.pack


open GMP.Near.Tiny (val)
open GMP.Panels.FrozenChart.EntryList (first second left right)

variable {v : ShelfDay W F.D F.Y} {a₀ a₁ a₂ : Axis.Face}
    {b : Bool} {sel t₀ : ℕ} {D : Front (FrozenChart.Row n m)} {ban : Classes.Ban}


variable {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape}
  {o : InitialRank.Command} {z₀ : Near.Replay.Ranks} {p : Atlas.Store}
  {reply : Near.Aggregate.Choice} {r₀ : Near.Row 4}
  {M : Markers.Table} {π : ℕ → Node n m}

attribute [local irreducible] read inspect Filter.raw line arm currentAt
    Near.Contact.makeColumn Near.Contact.columnRanks Near.Short.rawBit


variable {a₃ : Engine.Prompt 4} {U : Short.Menu}

theorem Tariff.relaxed (price : Tariff i tr C)
    (present : Present i Q n m (h.pack.1.1,S) v q g)
    (ok : Q.valid e) (fee : Budget i e H)
    (issue : i.issue e = ((Tree.capacity n m,d),(B.purpose r y sel,a₁,a₂),j))
    (size : x.s.2.2.size = numRows n m) (extra : C+3*H ≤ x.extra)
    (acc : Reports x Q U a₃ (offer h B F v q g S r y sel a₁ a₂)) :
    Pure.Probe x.s x.r (i.pack tr) (values F n (h.pack.1.1,S) v q g)
      U a₃.1 a₃.2.1 false a₃.2.2 e x.extra Q := by
  refine ⟨?_,?_,?_,acc.pair⟩
  · intro owner a _
    exact (price.cuts _ H fee).2.trans extra
  · intro b hb owner
    obtain ⟨truth,bill⟩ := price.truth (owner := owner) (r₀ := x.r) (X := a₃.2.1)
      (cols := a₃.2.2) present ok fee (hb.1.trans_eq size)
    rw [present.upper ok issue] at truth
    refine ⟨fun a => truth.trans ((acc.test _ hb).1 a),?_,bill.trans extra⟩
    exact fun eligible passes => (acc.test _ hb).2 eligible (truth.symm.trans passes)
  intro b hb l hl owner _
  exact price.same present ok fee (hb.1.trans_eq size) (hl.1.trans_eq size)

end GMP.Near.Vista

/-!
# Numerical guarantee for the actual non-tiny rectangle request

The two high faces come from the same request used by the pivot
atlas. The only surplus answers are deleted or forbidden by the
color layer. Its negative responses exclude every actual hit.
-/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Queries
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r y z : FrozenChart.Row n m} {f : Bool} {A : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points}
  {B : h.Bag} {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}
  {e : E} {Q : Bins.Snapshot E} {g : ℕ → Bool} {q : Tour.Quick.State}
  {x : Engine.Batch 4} {w : W} {d₀ : F.D} {y₀ : F.Y} {rank rot : ℕ → ℕ}

attribute [local irreducible] FrozenChart.pack


open GMP.Near.Tiny (val)
open GMP.Panels.FrozenChart.EntryList (first second left right)

variable {v : ShelfDay W F.D F.Y} {a₀ a₁ a₂ : Axis.Face}
    {b : Bool} {sel t₀ : ℕ} {D : Front (FrozenChart.Row n m)} {ban : Classes.Ban}


variable {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape}
  {o : InitialRank.Command} {z₀ : Near.Replay.Ranks} {p : Atlas.Store}
  {reply : Near.Aggregate.Choice} {r₀ : Near.Row 4}
  {M : Markers.Table} {π : ℕ → Node n m}

attribute [local irreducible] read inspect Filter.raw line arm currentAt
    Near.Contact.makeColumn Near.Contact.columnRanks Near.Short.rawBit


open GMP.Panels.FrozenChart.EntryList (Primed)

attribute [local irreducible] Tier.probe Atlas.double InitialRank.compute EntryList.request

theorem Tariff.probe (price : Tariff i tr C) (phys : Correct F B v q)
    (present : Present i Q n m (h.pack.1.1,S) v q g)
    (ok : Q.valid e) (fee : Budget i e H)
    (keep : ∀ z : FrozenChart.Row n m, Q.active z.val → g z.val = true)
    (live : ∀ z : FrozenChart.Row n m, g z.val = true → B.sense true z)
    (extra : C+3*H ≤ x.extra)
    (issue : i.issue e = ((Tree.capacity n m,d),(B.purpose r y sel,a₁,a₂),j))
    (shape : Stage.Valid f h A u c P S x.s x.r)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (prepared : Boundary.Prepared h π L M) (primed : Primed h M P out ℓ.time p)
    (base : ThinBase h P d)
    (flight : T.Travels true B ℓ) (log : T.Recorded ℓ.time out)
    (msg : B.Inquiry true D r y sel ban) (grade : h.rank r = d+1)
    (reach : B.purpose r y sel = 2 → (B.view true).virtual.Reach r y)
    (side : f = InitialRank.forward d) (off : (B.filterAt r y sel false).1 = false)
    (l : Shown false (h.token r) a₁) (rgt : Shown false (h.token y) a₂)
    (av : ∀ z : FrozenChart.Row n m, Aggregate.available Q j z.val ↔ Posts.Permitted D ban z) :
    let z := Tier.probe f (Tier.draw h P u c p d j (B.purpose r y sel,a₁,a₂))
    Pure.Probe x.s x.r (i.pack tr) (values F n (h.pack.1.1,S) v q g)
      (Atlas.menu k x.s ℓ.time p) z.1.1 z.1.2.1 false z.1.2.2 e x.extra Q := by
  obtain ⟨_,call⟩ := Tier.route f
  obtain ⟨_,run⟩ := EntryList.double_spec
  let slot := Tier.draw h P u c p d j (B.purpose r y sel,a₁,a₂)
  obtain ⟨eq,_⟩ := call slot
  have hd := Nat.le_of_lt_succ base.bound
  have mounted := primed.atLevel hd
  obtain ⟨_,rec⟩ := mounted.tape base flight log
  have chart : Nonempty (Tree.Chart G s A) := by
    obtain ⟨_,_,_,pl⟩ := shape
    obtain ⟨a,_⟩ := pl.location.names
    exact ⟨a⟩
  obtain ⟨basis⟩ := chart
  have tx := EntryList.command flight log basis prepared primed.ready mounted msg grade reach l rgt
  have small : (Tier.command slot).2 < Replay.span ℓ.time := by
    have y := tx.small
    rw [rec.size_eq] at y
    exact y
  obtain ⟨a₀,b₀⟩ := EntryList.sent msg grade l rgt
  obtain ⟨sent,_⟩ := run (j := j) primed base flight log a₀ b₀ small
  have rep := reports shape prepared.library stored rec msg grade side hd off l rgt tx sent
    phys keep live av
  dsimp only
  rw [eq]
  exact price.relaxed present ok fee issue shape.size extra rep

end GMP.Near.Vista
