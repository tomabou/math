import GMP.Near.Stage.Build

/-!
# One actual numerical query

The output is a prompt to the matching orientation engine. The
last scalar of the request is the stable one-based exclusion row,
or zero if there is no exclusion.
-/

namespace GMP.Near.Tier

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Near.Pivots (Origin Message)
open GMP.Near.Aggregate (Choice)


abbrev Request := (ℕ × ℕ) × EntryList.Selection × ℕ
abbrev Target := Atlas.Desk × Near.Contact.Base × Cluster.Store
abbrev Input := Target × Request
abbrev Packet := (Near.Row 4 × Short.Columns) × Message

def terrain (z : Target) : Near.Contact.Terrain := (z.2.1,z.2.2,z.1.2.2.2)

def command (z : Input) :=
  EntryList.request (Registry.book z.2.1.1 z.2.1.2 z.1.1.1.2.2,z.1.1.2.1,z.2.1.2,z.2.2.1)

def issue (f : Bool) (z : Input × InitialRank.Command) : Packet :=
  let q := Near.Contact.makeColumn f (terrain z.1.1,z.2.1)
  let w := Near.Contact.columnRanks f (terrain z.1.1,z.2.1)
  let s := EntryList.send z.1.2.2.1
  ((q,w),z.1.2.1.2,s,z.2.2,z.1.2.2.2)

def packet (f : Bool) (z : Input) := issue f (z,command z)

def commandCode : Formula Bit command := by
  fixed_formula [EntryList.requestCode]

def issueCode (f : Bool) : Formula Bit (issue f) := by
  fixed_formula [Near.Contact.queryCode f,Near.Contact.columnCode f,EntryList.sendCode]

def packetCode (f : Bool) : Formula Bit (packet f) :=
  commandCode.save (issueCode f)

def access (z : Input × Packet) := Atlas.double (z.1.1.1,z.2.2)
def join (x : Packet × Choice) : Engine.Prompt 4 := (x.1.1.1,x.2,x.1.1.2)

def probe (f : Bool) (z : Input) : Run (Engine.Prompt 4) :=
  let w := Fixed.stage (packetCode f).run access z
  (join w.1,w.2)

attribute [local irreducible] Atlas.double

theorem checkedAccess : Checked Bit (fun z => keep z (access z)) := by
  have pre : Move Bit (fun z : Input × Packet =>
      ((z.1.1.2,z.1.2,z.2.1),z.1.1.1,z.2.2)) := by certify_cost
  exact checkedFocus pre (w := fun z => (((z.2.1,z.1.1),z.1.2.1),z.1.2.2,z.2.2))
    (by certify_cost) (fun _ => rfl) Atlas.checkedDouble

theorem checked (f : Bool) : Checked Bit (fun z => keep z (probe f z)) := by
  have out : Move Bit (fun z : (Input × Packet) × Choice =>
      (z.1.1,join (z.1.2,z.2))) := by unfold join; certify_cost
  exact .output (.bind (packetCode f).check checkedAccess) out

end GMP.Near.Tier

namespace GMP.Near.Tier

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Near.Pivots (Origin Message)
open GMP.Near.Aggregate (Choice)

def message (a : Request) (o : InitialRank.Command) : Pivots.Message :=
  (a.1.2,EntryList.send a.2.1,o.2,a.2.2)

def prompt (f : Bool) (e : Near.Contact.Terrain) (o : InitialRank.Command) (c : Choice) :
    Engine.Prompt 4 :=
  (Near.Contact.makeColumn f (e,o.1),c,Near.Contact.columnRanks f (e,o.1))

attribute [local irreducible] Atlas.double Near.Contact.makeColumn Near.Contact.columnRanks
  InitialRank.compute command

theorem route (f : Bool) : ∃ A : ℕ, ∀ z : Tier.Input, let o := command z
    let e := Atlas.double (z.1.1,message z.2 o)
    (probe f z).1 = prompt f (terrain z.1) o e.1 ∧ (probe f z).2 ≤ e.2+A := by
  obtain ⟨A,b⟩ := (packetCode f).bounded
  refine ⟨A+1,?_⟩
  intro z
  have := b z
  simp only [probe,Fixed.stage,Cost.bind,Reduction.ArrayCode.keep,(packetCode f).value,
    packet,issue,access,message,join,prompt]
  exact ⟨trivial,by omega⟩

end GMP.Near.Tier

namespace GMP.Near.Tier

open GMP.Queries GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack

variable {Y : Type} {D : Front (FrozenChart.Row n m)} {sel : ℕ} {ban : Classes.Ban}
  {y : FrozenChart.Row n m} {B : h.Bag} {q : Atlas.Store} {x : Engine.Batch 4}
  {b : Bins.Snapshot Y} {U : Short.Menu} {ans : Engine.Prompt 4}

def wanted (B : h.Bag) (D : Front (FrozenChart.Row n m))
    (r y : FrozenChart.Row n m) (sel : ℕ) (i : ℕ) :=
  ∃ z : FrozenChart.Row n m, z.val = i ∧ B.wanted true D r y sel z ≠ 0

def target (B : h.Bag) (D : Front (FrozenChart.Row n m))
    (r y : FrozenChart.Row n m) (sel : ℕ) (ban : Classes.Ban) (i : ℕ) :=
  ∃ z : FrozenChart.Row n m, z.val = i ∧ Posts.Permitted D ban z ∧ h.suspended z = false ∧
    B.wanted true D r y sel z ≠ 0

structure Supported (f : Bool) (B : h.Bag) (D : Front (FrozenChart.Row n m))
    (r y : FrozenChart.Row n m) (sel : ℕ) (ban : Classes.Ban) (x : Engine.Batch 4)
    (b : Bins.Snapshot Y) (U : Short.Menu) (ans : Engine.Prompt 4) : Prop where
  legal : Near.Legal x.n x.s.1.2.1 ans.1
  exact : Short.Exact f x.s ans.1 x.r.1 false ans.2.2
  matchTest : Short.Matches f x.s ans.1 x.r.1 U b ans.2.1 (wanted B D r y sel)
  goal : ∀ i, Aggregate.goal x.s ans.1 (Aggregate.eligible b ans.2.1.2 (wanted B D r y sel)) i ↔
    target B D r y sel ban i

end GMP.Near.Tier

/-! # Legal contact geometry and exclusion of precisely the permitted color -/

namespace GMP.Near.Tier

open GMP.Queries GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack

variable {Y : Type} {D : Front (FrozenChart.Row n m)} {sel : ℕ} {ban : Classes.Ban}
  {y z : FrozenChart.Row n m} {B : h.Bag} {q : Atlas.Store} {x : Engine.Batch 4}
  {b : Bins.Snapshot Y} {U : Short.Menu} {ans : Engine.Prompt 4}
  {p : Pivots.Bundle} {o : InitialRank.Command} {a₁ a₂ : Axis.Face}
  {s₁ s₂ : Pivots.Tilt} {M : Markers.Table} {w j : ℕ}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {rot : ℕ → Node n m}
  {reply : Near.Aggregate.Choice}

attribute [local irreducible] Near.Contact.makeColumn Near.Contact.columnRanks Near.Short.rawBit


theorem answer (v : Stage.Valid f h F u c P S g A)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (a : InitialRank.Agreement h F P p.1.1 d s₁ s₂ o)
    (side : f = InitialRank.forward d) (hd : d ≤ k) :
    Near.Legal g.1.1 g.1.2.1 (Near.Contact.makeColumn f ((u,c,P),o.1)) ∧
    Short.Exact f g (Near.Contact.makeColumn f ((u,c,P),o.1)) A.1 false
      (Near.Contact.columnRanks f ((u,c,P),o.1)) := by
  obtain ⟨sz,l,e,pl⟩ := v
  have ok : Near.Contact.Offered f n m g.1.2.1 F o.1 := by
    rw [side,sz]
    exact ⟨a.offered.1.trans (Nat.lt_succ_self _),a.offered.2⟩
  have can : Near.Contact.direction f false = false := by cases f <;> rfl
  rw [← can]
  apply pl.response ok
  intro i hi eq
  let z : FrozenChart.Row n m := ⟨i,hi.trans_eq e.size⟩
  rw [e.row z,Stage.number,a.number] at eq
  have w := (Stage.tag_eq hd).mp eq
  have th := a.separated (Stage.shown lib stored w.1) w.1 w.2.2.1
  rw [e.row z,Stage.assigned w,side]
  exact th

theorem goal (v : Stage.Valid f h F u c P S g A)
    (msg : B.Inquiry true D r y sel ban) (grade : h.rank r = d+1)
    (side : f = InitialRank.forward d) (hd : d ≤ k)
    (av : ∀ i : FrozenChart.Row n m, Aggregate.available b j i.val ↔ Posts.Permitted D ban i)
    {r₀ : Near.Row 4} (label : r₀.1 = d) (i : ℕ) :
    Aggregate.goal g r₀ (Aggregate.eligible b j (wanted B D r y sel)) i ↔
      target B D r y sel ban i := by
  constructor
  · rintro ⟨_,e,⟨z,rfl,nz⟩,use⟩
    exact ⟨z,rfl,(av z).mp use,((v.level z hd).mp (e.trans label)).2.1,nz⟩
  rintro ⟨z,rfl,use,plain,nz⟩
  have on := B.known (B.kept_at msg.refines use.1)
  have lev := msg.next_level nz
  have eq : h.rank z = d := Nat.succ.inj (lev.symm.trans grade)
  have assigned : Stage.Assigned f h z d := ⟨on,plain,eq,hd,side.symm⟩
  exact ⟨z.isLt.trans_eq v.size.symm,((v.level z hd).mpr assigned).trans label.symm,
    ⟨z,rfl,nz⟩,(av z).mpr use⟩

theorem mark {a b : Bool} (e : Cluster.flag (a = true) = Cluster.flag (b = true)) : a = b := by
  cases a <;> cases b <;> simp [Cluster.flag] at *

theorem wanted_iff : wanted B D r y sel z.val ↔ B.wanted true D r y sel z ≠ 0 := by
  constructor
  · rintro ⟨w,e,v⟩
    rwa [← Fin.ext e]
  exact fun v => ⟨z,rfl,v⟩

end GMP.Near.Tier

/-!
# Every row that can still win has the exact requested sign
-/

namespace GMP.Near.Tier

open GMP.Queries GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack

variable {Y : Type} {D : Front (FrozenChart.Row n m)} {sel : ℕ} {ban : Classes.Ban}
  {y z : FrozenChart.Row n m} {B : h.Bag} {q : Atlas.Store} {x : Engine.Batch 4}
  {b : Bins.Snapshot Y} {U : Short.Menu} {ans : Engine.Prompt 4}
  {p : Pivots.Bundle} {o : InitialRank.Command} {a₁ a₂ : Axis.Face}
  {s₁ s₂ : Pivots.Tilt} {M : Markers.Table} {w j : ℕ}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {rot : ℕ → Node n m}
  {reply : Near.Aggregate.Choice}

attribute [local irreducible] Near.Contact.makeColumn Near.Contact.columnRanks Near.Short.rawBit

open GMP.Panels.FrozenChart.EntryList (Primed)
variable {r₀ : Near.Row 4} {z₀ : Replay.Ranks}


theorem age (e : EntryList.Primed h M P out w q) (hd : d ≤ k) :
    (Atlas.fetch q d).1.1.1 = w := (e.atLevel hd).time

theorem numerical (v : Stage.Valid f h F u c P S g A)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (rec : T.Tape true B ℓ P d out z₀ (Atlas.fetch q d))
    (msg : B.Inquiry true D r y sel ban) (grade : h.rank r = d+1)
    (side : f = InitialRank.forward d) (hd : d ≤ k)
    (off : (B.filterAt r y sel false).1 = false)
    (l : Shown false (h.token r) a₁) (right : Shown false (h.token y) a₂)
    (tx : InitialRank.Agreement h F P (Atlas.fetch q d).1.1 d
      (EntryList.send (B.purpose r y sel,a₁,a₂)).1 (EntryList.send (B.purpose r y sel,a₁,a₂)).2 o)
    (sent : Pivots.Reply (T.sequence true d) (Atlas.fetch q d)
      (EntryList.left h r (B.purpose r y sel)) (EntryList.right h y (B.purpose r y sel))
      o.2 j reply) (ref : j ≤ b.references)
    (av : ∀ i : FrozenChart.Row n m, Aggregate.available b j i.val ↔ Posts.Permitted D ban i) :
    Short.Matches f g (Near.Contact.makeColumn f ((u,c,P),o.1)) A.1
      (Atlas.menu k g ℓ.time q) b reply (wanted B D r y sel) := by
  have label : (Near.Contact.makeColumn f ((u,c,P),o.1)).1 = d :=
    (Near.Contact.column_number _ _ _).trans tx.number
  have eq := (answer (p := Atlas.fetch q d) v lib stored tx side hd).2
  have valid := sent.valid
  rw [rec.size_eq] at valid
  refine ⟨valid,sent.ref.trans_le ref,?_⟩
  intro β i hi reg bit live
  have lev := reg.trans label
  let z : FrozenChart.Row n m := ⟨i,hi.trans_eq v.size⟩
  have ass := (v.level z hd).mp lev
  have status := (av z).mp (by rw [← sent.ref]; exact live)
  have safe := Stage.shown lib stored ass.1
  have id := mark (bit.symm.trans (eq.bit i hi reg))
  have slot : Replay.seen g (Atlas.deck k q) i = (Atlas.fetch q d).1 := by
    rw [Replay.seen,lev,Atlas.deck_eq hd]
  change Replay.accepts (Replay.seen g (Atlas.deck k q) i)
    (Aggregate.copy reply β) (Short.pos A.1 z.val) ↔ wanted B D r y sel z.val
  change β = Short.rawBit false (Short.pos A.1 z.val)
    (Near.Contact.columnRanks f ((u,c,P),o.1)) at id
  rw [id,slot,wanted_iff,v.axis ass,side]
  obtain ⟨_,_,_,pl⟩ := v
  exact EntryList.accepts rec msg grade l right safe status ass.2.2.1 ass.2.1 off
    pl.location.order_eq rfl tx sent

end GMP.Near.Tier

/-! # Complete geometry, for a checked prompt on one orientation -/

namespace GMP.Near.Tier

open GMP.Queries GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack

variable {Y : Type} {D : Front (FrozenChart.Row n m)} {sel : ℕ} {ban : Classes.Ban}
  {y z : FrozenChart.Row n m} {B : h.Bag} {q : Atlas.Store} {x : Engine.Batch 4}
  {b : Bins.Snapshot Y} {U : Short.Menu} {ans : Engine.Prompt 4}
  {p : Pivots.Bundle} {o : InitialRank.Command} {a₁ a₂ : Axis.Face}
  {s₁ s₂ : Pivots.Tilt} {M : Markers.Table} {w j : ℕ}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {rot : ℕ → Node n m}
  {reply : Near.Aggregate.Choice}

attribute [local irreducible] Near.Contact.makeColumn Near.Contact.columnRanks Near.Short.rawBit

open GMP.Panels.FrozenChart.EntryList (Primed)
variable {r₀ : Near.Row 4} {z₀ : Replay.Ranks}


theorem prompt_ok
    (v : Stage.Valid f h F u c P S x.s x.r)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (rec : T.Tape true B ℓ P d out z₀ (Atlas.fetch q d))
    (msg : B.Inquiry true D r y sel ban) (grade : h.rank r = d+1)
    (side : f = InitialRank.forward d) (off : (B.filterAt r y sel false).1 = false)
    (l : Shown false (h.token r) a₁) (right : Shown false (h.token y) a₂)
    (tx : InitialRank.Agreement h F P (Atlas.fetch q d).1.1 d
      (EntryList.send (B.purpose r y sel,a₁,a₂)).1 (EntryList.send (B.purpose r y sel,a₁,a₂)).2 o)
    (sent : Pivots.Reply (T.sequence true d) (Atlas.fetch q d)
      (EntryList.left h r (B.purpose r y sel)) (EntryList.right h y (B.purpose r y sel))
      o.2 j reply) (ref : j ≤ b.references)
    (av : ∀ i : FrozenChart.Row n m, Aggregate.available b j i.val ↔ Posts.Permitted D ban i) :
    Supported f B D r y sel ban x b (Atlas.menu k x.s ℓ.time q) (prompt f (u,c,P) o reply) := by
  have hd : d ≤ k := Nat.le_of_lt_succ rec.base.bound
  have ⟨ok,law⟩ := answer (p := Atlas.fetch q d) v lib stored tx side hd
  refine ⟨ok,law,numerical v lib stored rec msg grade side hd off l right tx sent ref av,?_⟩
  simp only [prompt,sent.ref]
  exact goal v msg grade side hd av ((Near.Contact.column_number _ _ _).trans tx.number)

def draw (h : FrozenChart G s t k a) (P : Tour.Points) (u : Near.Contact.Base)
    (c : Cluster.Store) (q : Atlas.Store) (d j : ℕ) (w : EntryList.Selection) : Tier.Input :=
  (((q,h.thinOrigin P),u,c),(Tree.capacity n m,d),w,j)

attribute [local irreducible] Tier.probe Atlas.double InitialRank.compute
  EntryList.request

def Supports (f : Bool) (C : ℕ) :=
  ∀ {Y : Type} {n m k d j sel : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit}
    {a : Frozen.Archive} {h : FrozenChart G s t k a} {B : h.Bag} {L : Trail.Library}
    {r y : FrozenChart.Row n m} {D : Front (FrozenChart.Row n m)} {ban : Classes.Ban}
    {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {S : Plugs.Store}
    {F : Array Tree.Row} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape}
    {q : Atlas.Store} {x : Engine.Batch 4} {b : Bins.Snapshot Y}
    {M : Markers.Table} {rot : ℕ → Node n m} {a₁ a₂ : Axis.Face},
    Stage.Valid f h F u c P S x.s x.r →
    Plugs.Materialized (k,L,h.pack.1.1) S →
    Boundary.Prepared h rot L M → Primed h M P out ℓ.time q → ThinBase h P d →
    T.Travels true B ℓ → T.Recorded ℓ.time out →
    B.Inquiry true D r y sel ban → h.rank r = d+1 →
    (B.purpose r y sel = 2 → (B.view true).virtual.Reach r y) →
    f = InitialRank.forward d → (B.filterAt r y sel false).1 = false →
    Shown false (h.token r) a₁ → Shown false (h.token y) a₂ →
    j ≤ b.references →
    (∀ i : FrozenChart.Row n m, Aggregate.available b j i.val ↔ Posts.Permitted D ban i) →
    let z := probe f (draw h P u c q d j (B.purpose r y sel,a₁,a₂))
    Supported f B D r y sel ban x b (Atlas.menu k x.s ℓ.time q) z.1 ∧
      z.2 ≤ C*Atlas.fee ℓ.time

theorem supported (f : Bool) : ∃ C, Supports f C := by
  obtain ⟨A,h⟩ := route f
  obtain ⟨B,run⟩ := EntryList.double_spec
  refine ⟨B+A,?_⟩
  intro Y n m k d j sel G s t a graph bag L r y D ban u c P S F T ℓ out q x b M rot a₁ a₂
    v stored prepared primed base flight log msg grade reach side off l right ref av
  let slot := draw graph P u c q d j (bag.purpose r y sel,a₁,a₂)
  obtain ⟨eq,cost⟩ := h slot
  have hd := Nat.le_of_lt_succ base.bound
  have mounted := primed.atLevel hd
  obtain ⟨_,rec⟩ := mounted.tape base flight log
  have chart : Nonempty (Tree.Chart G s F) := by
    obtain ⟨_,_,_,pl⟩ := v
    obtain ⟨w,_⟩ := pl.location.names
    exact ⟨w⟩
  obtain ⟨basis⟩ := chart
  have tx := EntryList.command flight log basis prepared primed.ready mounted msg grade reach l right
  have small : (Tier.command slot).2 < Replay.span ℓ.time := by
    have e := tx.small
    rw [rec.size_eq] at e
    exact e
  obtain ⟨a₀,b₀⟩ := EntryList.sent msg grade l right
  obtain ⟨sent,fee⟩ := run (j := j) primed base flight log a₀ b₀ small
  change Supported _ _ _ _ _ _ _ _ _ _ (probe f slot).1 ∧ (probe f slot).2 ≤ _
  rw [eq]
  refine ⟨prompt_ok v prepared.library stored rec msg grade side off l right tx sent ref av,?_⟩
  rw [Nat.add_mul]
  exact cost.trans (Nat.add_le_add fee (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

end GMP.Near.Tier
