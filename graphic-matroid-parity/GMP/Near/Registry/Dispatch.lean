import GMP.Near.Registry.Extension

/-!
# Actual one-column and two-column requests

A double request follows a reachable pair of adjacent columns.
The two exceptional routes only require single columns.
-/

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

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)
open GMP.Near.Fixed

variable {r y z : Row n m} {D : Front (Row n m)} {sel : ℕ} {ban : Classes.Ban}
    {a₁ a₂ : Axis.Face} {F : Array Tree.Row}


def first (sel : ℕ) := !(decide (sel = 1))
def second (sel : ℕ) := !(decide (sel = 0))

def left (h : FrozenChart G s t k a) (r : Row n m) (sel : ℕ) : Column h.Badge :=
  (first sel,h.token r)

def right (h : FrozenChart G s t k a) (y : Row n m) (sel : ℕ) : Column h.Badge :=
  (second sel,h.token y)

theorem joint (p : Boundary.Prepared h R L M)
    (msg : B.Inquiry ε D r y sel ban) (grade : h.rank r = d+1)
    (reach : B.purpose r y sel = 2 → (B.view ε).virtual.Reach r y) :
    h.ThirdPoint (demand B R L d)
      (InitialRank.mass (left h r (B.purpose r y sel)) + InitialRank.mass (right h y (B.purpose r y sel))) := by
  have idx := Boundary.indexed p.library p.gate
  have l := B.labelled ε p.library.lineage idx grade
  have t := B.labelled ε p.library.lineage idx (msg.same.symm.trans grade)
  rw [Bag.currentColumn,ite_eq_left msg.first] at l
  rw [Bag.currentColumn,ite_eq_left msg.second] at t
  have le := msg.purpose_le
  by_cases zero : B.purpose r y sel = 0
  · simp [zero,InitialRank.mass,left,right,first,second]
    exact B.single_column l _
  by_cases one : B.purpose r y sel = 1
  · simp [one,InitialRank.mass,left,right,first,second]
    exact B.single_column t _
  have both : B.purpose r y sel = 2 := by omega
  have free := msg.double_free both
  simp [both,InitialRank.mass,left,right,first,second]
  exact B.joint_column (reach both) (fun f => free.2 (B.forced_latched f))
    (fun f => free.1 (B.forced_latched f))
    (fun i h₀ => mem_image_of_mem _ h₀) l t

abbrev Selection := ℕ × Axis.Face × Axis.Face
def send (z : Selection) : Tilt × Tilt :=
  ((first z.1,z.2.1),second z.1,z.2.2)

def sendCode : Formula Bit send := by fixed_formula

theorem sent (msg : B.Inquiry ε D r y sel ban) (grade : h.rank r = d+1)
    (a : Shown false (h.token r) a₁) (b : Shown false (h.token y) a₂) :
    let j := B.purpose r y sel
    Sending B ε d (left h r j) (send (j,a₁,a₂)).1 ∧
    Sending B ε d (right h y j) (send (j,a₁,a₂)).2 :=
  ⟨⟨rfl,fun _ => ⟨a,msg.first,grade⟩⟩,
   ⟨rfl,fun _ => ⟨b,msg.second,msg.same.symm.trans grade⟩⟩⟩

end EntryList
end GMP.Panels.FrozenChart

/-! # From a legal dispatch to the concrete point query -/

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

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)
open GMP.Near.Fixed

variable {r y z : Row n m} {D : Front (Row n m)} {sel : ℕ} {ban : Classes.Ban}
    {a₁ a₂ : Axis.Face} {F : Array Tree.Row}

variable {j₀ : ℕ} {c : Near.Aggregate.Choice} {a₀ : Axis.Face} {e : Near.Contact.Terrain}
    {z₀ : Near.Replay.Ranks}
attribute [local irreducible] InitialRank.compute


abbrev Plan := Near.Third.Book × ℕ × ℕ × Selection

def request (x : Plan) :=
  let f := send x.2.2.2
  InitialRank.compute (x.1,x.2.1,x.2.2.1,f)

def requestCode : Formula Bit request := by fixed_formula [sendCode,InitialRank.computeCode]

theorem command (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (basis : Tree.Chart G s F) (prep : Boundary.Prepared h R L M)
    (ready : Ready (source h M out ℓ.time) u)
    (installed : At h P out ℓ.time d u p)
    (msg : B.Inquiry ε D r y sel ban) (grade : h.rank r = d+1)
    (reach : B.purpose r y sel = 2 → (B.view ε).virtual.Reach r y)
    (a : Shown false (h.token r) a₁) (b : Shown false (h.token y) a₂) :
    let j := B.purpose r y sel
    let w := send (j,a₁,a₂)
    InitialRank.Agreement h F P p.1.1 d w.1 w.2
      (request (Near.Registry.book (Tree.capacity n m) d u,n,d,j,a₁,a₂)) := by
  have hd : d ≤ k := by have := h.rank_bound r; omega
  obtain ⟨l,r⟩ := sent msg grade a b
  exact InitialRank.compute_ok basis prep.library l r (Nat.lt_succ_of_le hd)
    (installed.extra ready) (existsIn flight log prep ready hd) (joint prep msg grade reach)

theorem wanted (msg : B.Inquiry ε D r y sel ban)
    (valid : Posts.Permitted D ban z) (level : h.rank r = h.rank z+1) :
    let j := B.purpose r y sel
    currentAt B (left h r j) (h.token z) + currentAt B (right h y j) (h.token z) =
      B.wanted ε D r y sel z := by
  have lo := B.kept_at msg.refines valid.1
  have l := B.corner msg.first lo level
  have q := B.corner msg.second lo (msg.same.symm.trans level)
  have small := msg.purpose_le
  unfold Bag.wanted Dispatch.Lookup.column
  by_cases zero : B.purpose r y sel = 0
  · simp [zero,currentAt,left,right,first,second,Dispatch.lookup,l]
  by_cases one : B.purpose r y sel = 1
  · simp [one,currentAt,left,right,first,second,Dispatch.lookup,q]
  have both : B.purpose r y sel = 2 := by omega
  simp [both,currentAt,left,right,first,second,Dispatch.lookup,l,q]

end EntryList
end GMP.Panels.FrozenChart

/-!
# Equality of the aggregate test and the wanted physical entry

The low row is ordinary. A suspended row and an active private
ceiling are answered outside this test.
-/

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

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)
open GMP.Near.Fixed

variable {r y z : Row n m} {D : Front (Row n m)} {sel : ℕ} {ban : Classes.Ban}
    {a₁ a₂ : Axis.Face} {F : Array Tree.Row}

variable {j₀ : ℕ} {c : Near.Aggregate.Choice} {a₀ : Axis.Face} {e : Near.Contact.Terrain}
    {z₀ : Near.Replay.Ranks}
attribute [local irreducible] InitialRank.compute


attribute [local irreducible] Near.Contact.columnRanks Near.Short.rawBit

theorem accepts {o : InitialRank.Command}
    (rec : T.Tape ε B ℓ P d out z₀ p)
    (msg : B.Inquiry ε D r y sel ban) (grade : h.rank r = d+1)
    (a : Shown false (h.token r) a₁) (b : Shown false (h.token y) a₂)
    (actual : Shown true (h.token z) a₀)
    (valid : Posts.Permitted D ban z) (level : h.rank z = d) (low : h.suspended z = false)
    (off : (B.filterAt r y sel false).1 = false)
    (fn : e.1.1.1 = n) (pts : e.2.2 = P)
    (tx : InitialRank.Agreement h F P p.1.1 d
      (send (B.purpose r y sel,a₁,a₂)).1 (send (B.purpose r y sel,a₁,a₂)).2 o)
    (receipt : Near.Pivots.Reply (T.sequence ε d) p (left h r (B.purpose r y sel))
      (right h y (B.purpose r y sel)) o.2 j₀ c) :
    Near.Replay.accepts p.1
      (Near.Aggregate.copy c (Near.Short.rawBit false (baseRanks P n d a₀.2)
        (Near.Contact.columnRanks (InitialRank.forward d) (e,o.1)))) (baseRanks P n d a₀.2) ↔
      B.wanted ε D r y sel z ≠ 0 := by
  have adj := grade.trans (congrArg (·+1) level.symm)
  have route := msg.passage valid adj low off
  obtain ⟨l,s⟩ := sent msg grade a b
  have day : Attends B ε d true (h.token z) a₀ :=
    ⟨actual,B.kept_at msg.refines valid.1,level⟩
  have lclear : (left h r (B.purpose r y sel)).1 = true → h.Apart r z :=
    fun g => (route.2.1 (by simpa [left,first] using g)).2
  have rclear : (right h y (B.purpose r y sel)).1 = true → h.Apart y z :=
    fun g => (route.2.2 (by simpa [right,second] using g)).2
  rw [← wanted msg valid adj]
  exact rec.score l s day low lclear rclear receipt (tx.equality fn pts _)

end EntryList
end GMP.Panels.FrozenChart
