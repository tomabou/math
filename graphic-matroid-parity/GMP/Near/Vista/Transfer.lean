import GMP.Near.Vista.Correct

/-! # The shell guard and a selected upper face -/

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


def arm (F : Thick.Device W Z) (n : ℕ) (R : Record) (v : ShelfDay W F.D F.Y)
    (q : Tour.Quick.State) (b : Bool) (a : Axis.Face) : Side :=
  (b,crest R a.1,read F n v q (false,a))

def bars (F : Thick.Device W Z) (n : ℕ) (R : Record) (v : ShelfDay W F.D F.Y)
    (q : Tour.Quick.State) (sel : ℕ) (l r : Axis.Face) : Upper :=
  (arm F n R v q (first sel) l,arm F n R v q (second sel) r)

theorem Present.upper {R : Record} {pair : ℕ × ℕ}
    (p : Present i Q n m R v q g) (ok : Q.valid e)
    (issue : i.issue e = (pair,(sel,a₁,a₂),j)) :
    i.upper e = bars F n R v q sel a₁ a₂ := by
  simp only [Inputs.upper,Inputs.high,inspect,p.source _ ok,p.day _ ok,p.quick _ ok,issue]
  rfl

theorem clear_iff (l : Shown false (h.token r) a₁) :
    intersects (line F n (h.pack.1.1,S) v q g z.val,
      arm F n (h.pack.1.1,S) v q b a₁) = false ↔
      (b = true → h.Apart r z) := by
  have id : a₁.1 = r.val := l.index
  change (b && decide (0 < crest (h.pack.1.1,S) a₁.1) &&
    decide (h.crest z = crest (h.pack.1.1,S) a₁.1)) = false ↔ _
  rw [id]
  change (b && decide (0 < h.crest r) && decide (h.crest z = h.crest r)) = false ↔ _
  cases b <;> simp [FrozenChart.Apart]
  omega

theorem estimate_eq (l u : Side) :
    val (estimate (l,u)) = if u.1 then value l.2.2 u.2.2 else 0 := by
  cases eq : u.1 <;> simp [estimate,eq,value,Tiny.val]

attribute [local irreducible] read value Filter.raw

theorem current (phys : Correct F B v q) (l : Shown false (h.token r) a₁)
    (low : Shown true (h.token z) (Stage.raw h S z))
    (on : B.sense true r) (live : B.sense true z)
    (grade : h.rank r = h.rank z+1) (far : b = true → h.Apart r z) :
    val (estimate (line F n (h.pack.1.1,S) v q g z.val,
      arm F n (h.pack.1.1,S) v q b a₁)) = currentAt B (b,h.token r) (h.token z) := by
  rw [estimate_eq]
  simp only [arm,line,currentAt]
  cases b
  · rfl
  exact phys l low on live grade (far rfl)

theorem surplus_iff (l : Shown false (h.token r) a₁) (s : Shown false (h.token y) a₂) :
    surplus (line F n (h.pack.1.1,S) v q g z.val,
      bars F n (h.pack.1.1,S) v q sel a₁ a₂) = false ↔
      g z.val = true ∧ (first sel = true → h.Apart r z) ∧
        (second sel = true → h.Apart y z) := by
  simp only [surplus,bars,Bool.or_eq_false_iff,Bool.not_eq_false',clear_iff l,clear_iff s,and_assoc]
  rfl

end GMP.Near.Vista

/-! # The direct calculation agrees with each physical score away from shells -/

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


attribute [local irreducible] read inspect Filter.raw line arm currentAt

def active (h : FrozenChart G s t k a) (g : ℕ → Bool)
    (r y z : FrozenChart.Row n m) (t₀ : ℕ) :=
  g z.val = true ∧ (first t₀ = true → h.Apart r z) ∧ (second t₀ = true → h.Apart y z)

def clears (B : h.Bag) (r y z : FrozenChart.Row n m) (t₀ : ℕ) :=
  currentAt B (left h r t₀) (h.token z) + currentAt B (right h y t₀) (h.token z) ≠ 0

theorem total_eq (phys : Correct F B v q)
    (l : Shown false (h.token r) a₁) (s : Shown false (h.token y) a₂)
    (low : Shown true (h.token z) (Stage.raw h S z))
    (on : B.sense true r) (other : B.sense true y) (live : B.sense true z)
    (grade : h.rank r = h.rank z+1) (rank : h.rank r = h.rank y)
    (valid : active h g r y z t₀) :
    score (line F n (h.pack.1.1,S) v q g z.val,
      bars F n (h.pack.1.1,S) v q t₀ a₁ a₂) = true ↔ clears B r y z t₀ := by
  rw [val_true,score,bars,val_add]
  simp only
  rw [current phys l low on live grade valid.2.1,
    current phys s low other live (rank.symm.trans grade) valid.2.2]
  rfl

theorem provisional (phys : Correct F B v q)
    (l : Shown false (h.token r) a₁) (s : Shown false (h.token y) a₂)
    (low : Shown true (h.token z) (Stage.raw h S z))
    (on : B.sense true r) (other : B.sense true y)
    (grade : h.rank r = h.rank z+1) (rank : h.rank r = h.rank y)
    (live : g z.val = true → B.sense true z)
    {P : Prop} (eq : active h g r y z t₀ → (P ↔ clears B r y z t₀)) :
    let yes := test (line F n (h.pack.1.1,S) v q g z.val,
      bars F n (h.pack.1.1,S) v q t₀ a₁ a₂)
    (P → yes = true) ∧ (active h g r y z t₀ → yes = true → P) := by
  let u := line F n (h.pack.1.1,S) v q g z.val
  let x := bars F n (h.pack.1.1,S) v q t₀ a₁ a₂
  have valid : surplus (u,x) = false ↔ active h g r y z t₀ := surplus_iff l s
  change (P → test (u,x) = true) ∧ (active h g r y z t₀ → test (u,x) = true → P)
  by_cases a : active h g r y z t₀
  · have same : score (u,x) = true ↔ P :=
      (total_eq phys l s low on other (live a.1) grade rank a).trans (eq a).symm
    rw [test,valid.mpr a,Bool.false_or]
    exact ⟨same.mpr,fun _ => same.mp⟩
  have surplus : surplus (u,x) = true := Bool.eq_true_of_not_eq_false (mt valid.mp a)
  exact ⟨fun _ => by rw [test,surplus,Bool.true_or],fun h => (a h).elim⟩

theorem active_now (msg : B.Inquiry true D r y sel ban) (permitted : Posts.Permitted D ban z)
    (grade : h.rank r = h.rank z+1) (low : h.suspended z = false)
    (off : (B.filterAt r y sel false).1 = false) (keep : g z.val = true) :
    active h g r y z (B.purpose r y sel) := by
  have path := msg.passage permitted grade low off
  exact ⟨keep,fun u => (path.2.1 (by simpa [EntryList.first] using u)).2,
    fun u => (path.2.2 (by simpa [EntryList.second] using u)).2⟩

end GMP.Near.Vista

/-! # Agreement with the menu, including the original pivot bits -/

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


noncomputable def offer (h : FrozenChart G s t k a) (B : h.Bag) (F : Thick.Device W Z)
    (v : ShelfDay W F.D F.Y) (q : Tour.Quick.State) (g : ℕ → Bool) (S : Plugs.Store)
    (r y : FrozenChart.Row n m) (sel : ℕ) (a₁ a₂ : Axis.Face) (j : ℕ) :=
  test (line F n (h.pack.1.1,S) v q g j,
    bars F n (h.pack.1.1,S) v q (B.purpose r y sel) a₁ a₂)

theorem agreement (shape : Stage.Valid f h A u c P S x.s x.r)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (rec : T.Tape true B ℓ P d out z₀ (Atlas.fetch p d))
    (msg : B.Inquiry true D r y sel ban) (grade : h.rank r = d+1)
    (side : f = InitialRank.forward d) (hd : d ≤ k)
    (l : Shown false (h.token r) a₁) (right : Shown false (h.token y) a₂)
    (tx : InitialRank.Agreement h A P (Atlas.fetch p d).1.1 d
      (EntryList.send (B.purpose r y sel,a₁,a₂)).1 (EntryList.send (B.purpose r y sel,a₁,a₂)).2 o)
    (sent : Pivots.Reply (T.sequence true d) (Atlas.fetch p d)
      (EntryList.left h r (B.purpose r y sel)) (EntryList.right h y (B.purpose r y sel))
      o.2 j reply)
    (live : ∀ z : FrozenChart.Row n m, g z.val = true → B.sense true z)
    (lev : (Near.row x.s z.val).1 = d)
    (valid : active h g r y z (B.purpose r y sel)) :
    (Atlas.menu k x.s ℓ.time p).choose reply false
      (Near.Contact.columnRanks f ((u,c,P),o.1)) z.val (Short.pos x.r.1 z.val) ↔
      clears B r y z (B.purpose r y sel) := by
  have ass := (shape.level z hd).mp lev
  have safe := Stage.shown lib stored ass.1
  have slot : Replay.seen x.s (Atlas.deck k p) z.val = (Atlas.fetch p d).1 := by
    rw [Replay.seen,lev,Atlas.deck_eq hd]
  change Replay.accepts (Replay.seen x.s (Atlas.deck k p) z.val)
    (Aggregate.copy reply (Short.rawBit false (Short.pos x.r.1 z.val)
      (Near.Contact.columnRanks f ((u,c,P),o.1)))) (Short.pos x.r.1 z.val) ↔ _
  rw [slot,shape.axis ass,side]
  obtain ⟨_,_,_,pl⟩ := shape
  obtain ⟨l₀,y₀⟩ := EntryList.sent msg grade l right
  have day : Attends B true d true (h.token z) (Stage.raw h S z) :=
    ⟨safe,live z valid.1,ass.2.2.1⟩
  exact rec.score l₀ y₀ day ass.2.1 valid.2.1 valid.2.2 sent
    (tx.equality pl.location.order_eq rfl _)

end GMP.Near.Vista
