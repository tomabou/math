import GMP.Near.Pivots.Install
import GMP.Near.Replay.Schedule
import GMP.Panels.Thick.Thin
import GMP.Correction.Separation

/-! # Each token in a replay file comes from a real GMP face -/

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


def thinOrigin (h : FrozenChart G s t k a) (P : Tour.Points) : Origin :=
  (n,h.pack.1.1,P)

def thinSource (h : FrozenChart G s t k a) (P : Tour.Points) (out : Axis.Tape) (t₀ d : ℕ) :
    Near.Pivots.Source := (h.thinOrigin P,out,k+1,t₀,d)

def thinToken (h : FrozenChart G s t k a) (P : Tour.Points) (b : Bool) (d : ℕ)
    (r : Row n m) (u : Units) :=
  Near.Pivots.inspect (h.thinOrigin P,b,d,r.val,u)

theorem mark_at (h : FrozenChart G s t k a) (b : Bool) (r : Row n m) :
    Contact.markAt (h.pack.1.1,b,r.val) = if b then h.loTag r else h.upTag r := by
  cases b <;> rfl

structure ThinFace (P : Tour.Points) (b : Bool) (d : ℕ) (e : h.Badge) (x : Token) : Prop where
  ready : h.allocatedRow e.row
  level : h.rank e.row = d
  shows : ∃ u, h.Shows u (h.stencil (h.socket b e)) ∧ x = h.thinToken P b d e.row u

theorem ThinFace.mark (l : ThinFace P b d e x) :
    x.1 = if b then h.loTag e.row else h.upTag e.row := by
  obtain ⟨u,_,rfl⟩ := l.shows
  exact h.mark_at _ _

theorem ThinFace.crest (l : ThinFace P b d e x) : x.1.1 = h.crest e.row := by
  rw [l.mark]
  cases b <;> rfl

theorem ThinFace.tag (l : ThinFace P b d e x) :
    x.1.2.2 = if b then (h.loTag e.row).2.2 else !(h.loTag e.row).2.2 := by
  rw [l.mark]
  cases b <;> rfl

structure ThinBase (h : FrozenChart G s t k a) (P : Tour.Points) (d : ℕ) : Prop where
  bound : d < k+1
  library : ∃ L, Trail.Valid h L
  tour : ∃ rot, Tour.Realizes G h.emptyBag.activeAt rot (Tour.rankAt P)

theorem ThinBase.entry (v : ThinBase h P d) (ε : Bool)
    (l : ThinFace P false (d+1) e x) (r : ThinFace P true d f y) :
    Near.Pivots.paired (x,y) = (h.emptyBag.view ε).physical.A e f := by
  obtain ⟨L,lib⟩ := v.library
  obtain ⟨rot,w⟩ := v.tour
  obtain ⟨u,hu,rfl⟩ := l.shows
  obtain ⟨z,hz,rfl⟩ := r.shows
  rw [first_pair (e := e) (f := f) ε v.bound lib w l.ready r.ready l.level r.level hu hz]
  rfl

theorem ThinBase.apart (v : ThinBase h P d) (ε : Bool)
    (l : ThinFace P false (d+1) e x) (r : ThinFace P true d f y)
    (far : h.Apart e.row f.row) :
    Near.Replay.raw x.2 y.2 = (h.emptyBag.view ε).physical.A e f := by
  obtain ⟨L,lib⟩ := v.library
  obtain ⟨rot,w⟩ := v.tour
  obtain ⟨u,hu,rfl⟩ := l.shows
  obtain ⟨z,hz,rfl⟩ := r.shows
  rw [first_pair_away (e := e) (f := f) ε v.bound lib w l.ready r.ready l.level r.level hu hz far]
  rfl

theorem ThinBase.accurate (v : ThinBase h P d) (ε : Bool)
    (l : ThinFace P false (d+1) e x) (r : ThinFace P true d f y) {b : Bool} :
    (if Near.Pivots.matchAt (if b then y else x) (if b then x else y)
      then Near.Pivots.paired (x,y) else Near.Replay.raw x.2 y.2) =
    (h.emptyBag.view ε).physical.A e f := by
  by_cases w : Near.Pivots.matchAt (if b then y else x) (if b then x else y)
  · rw [ite_eq_left w,v.entry ε l r]
  · rw [ite_eq_right w]
    apply v.apart ε l r
    unfold Apart
    cases b <;> simp only [Near.Pivots.matchAt,Bool.false_eq_true,↓reduceIte,l.crest,r.crest] at w <;>
      omega

end GMP.Panels.FrozenChart

/-! # Every selected face in one actual rectangle -/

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

namespace Itinerary

structure Tape (T : h.Itinerary) (ε : Bool) (B : h.Bag) (ℓ : Tracks.Ledger G)
    (P : Tour.Points) (d : ℕ) (out : Axis.Tape) (z : Near.Replay.Ranks) (p : Bundle) : Prop where
  base : ThinBase h P d
  flight : T.Travels ε B ℓ
  record : T.Recorded ℓ.time out
  mounted : Near.Pivots.Mounted (h.thinSource P out ℓ.time d) z p

def chosen (T : h.Itinerary) (b : Bool) (d i : ℕ) (β : Fin 2) :=
  h.realToken (rowOf (T.rows i) β (Near.Pivots.rank d b))
def placed (p : Bundle) (b : Bool) (i : ℕ) (β : Fin 2) :=
  Near.Pivots.token (Near.Pivots.side (Near.Pivots.lines p) b) (Near.Replay.slot i β)


end Itinerary

namespace Itinerary.Tape

variable (rec : T.Tape ε B ℓ P d out z p)
include rec


theorem size_eq : p.1.1.1 = ℓ.time := rec.mounted.days_eq

theorem rank_le (b : Bool) : Near.Pivots.rank d b ≤ k+1 := by
  have v := rec.base.bound
  unfold Near.Pivots.rank
  split <;> omega

theorem tagged (b : Bool) (hi : i < ℓ.time) (β : Fin 2) :
    ThinFace P b (Near.Pivots.rank d b) (T.chosen b d i β) (placed p b i β) := by
  let src := h.thinSource P out ℓ.time d
  have page := rec.record.exactAt i hi d rec.base.bound
  have desc : h.Stamped b (rowOf (T.rows i) β (Near.Pivots.rank d b))
      (Near.Pivots.atTime src b i β) := by
    cases b
    · exact page.top β
    exact page.bottom β
  obtain ⟨Y,_⟩ := rec.flight.step i hi
  obtain ⟨on,grade⟩ := Y.upper β (rec.rank_le b)
  refine ⟨(T.spot i).known on,grade,?_⟩
  have eq := rec.mounted.log.saved b i hi β
  let y := Near.Pivots.atTime src b i β
  have addr : y.1 = (T.chosen b d i β).row.val :=
    desc.1.trans (by rw [chosen,h.real_row])
  refine ⟨y.2,desc.2,?_⟩
  refine eq.trans ?_
  change Near.Pivots.inspect (src.1,b,Near.Pivots.rank d b,y) = _
  rw [thinToken,← addr]
  rfl

theorem mark (b : Bool) (hi : i < ℓ.time) (β : Fin 2) :
    (placed p b i β).1.1 = h.crest (rowOf (T.rows i) β (Near.Pivots.rank d b)) := by
  rw [(rec.tagged b hi β).crest,chosen,h.real_row]

theorem turn (b : Bool) (hi : i < ℓ.time) (β : Fin 2) :
    let s := (h.loTag (rowOf (T.rows i) β (Near.Pivots.rank d b))).2.2
    (placed p b i β).1.2.2 = if b then s else !s := by
  dsimp only
  rw [(rec.tagged b hi β).tag,chosen,h.real_row]

theorem unique (b : Bool) : Near.Pivots.Unique (Near.Pivots.side (Near.Pivots.lines p) b) := by
  intro i hi j hj pos eq
  have len : (Near.Pivots.side (Near.Pivots.lines p) b).size = 2*ℓ.time := rec.mounted.log.size b
  obtain ⟨i,dayi,β,rfl⟩ := Near.Pivots.slot_split (hi.trans_eq len)
  obtain ⟨j,dayj,γ,rfl⟩ := Near.Pivots.slot_split (hj.trans_eq len)
  let x := rowOf (T.rows i) β (Near.Pivots.rank d b)
  let y := rowOf (T.rows j) γ (Near.Pivots.rank d b)
  change 0 < (placed p b i β).1.1 at pos
  change Near.Pivots.tag (placed p b i β) = Near.Pivots.tag (placed p b j γ) at eq
  have left : h.crest x = h.crest y :=
    (rec.mark b dayi β).symm.trans ((congrArg Prod.fst eq).trans (rec.mark b dayj γ))
  have right : (h.loTag x).2.2 = (h.loTag y).2.2 := by
    have flag := congrArg Prod.snd eq
    change (placed p b i β).1.2.2 = (placed p b j γ).1.2.2 at flag
    rw [rec.turn b dayi β,rec.turn b dayj γ] at flag
    split at flag
    · exact flag
    simpa using flag
  have u := rec.flight.color_injective (x := (⟨i,dayi⟩,β)) (y := (⟨j,dayj⟩,γ))
    (rec.rank_le b) (M := h.crest x) (pos.trans_eq (rec.mark b dayi β)) rfl left.symm right
  exact congrArg (fun m : Fin ℓ.time × Fin 2 => Near.Replay.slot m.1.val m.2) u

end Itinerary.Tape
end GMP.Panels.FrozenChart

/-! # Exactness of replay at an arbitrary physical location -/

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

namespace Itinerary.Tape

variable (rec : T.Tape ε B ℓ P d out z p)
include rec


theorem capture : Near.Replay.Captured (T.sequence ε d) p.1.1 := by
  intro i hi β j hj γ
  have di := hi.trans_eq rec.size_eq
  have dj := hj.trans_eq rec.size_eq
  have v := rec.mounted.records.bits _ (Near.Replay.slot_lt di β) _ (Near.Replay.slot_lt dj γ)
  refine v.trans ?_
  change _ = ((T.spot 0).view ε).physical.A (T.chosen false d i β) (T.chosen true d j γ)
  rw [rec.flight.start]
  exact rec.base.entry ε (rec.tagged false di β) (rec.tagged true dj γ)

theorem loaded : Near.Pivots.Loaded (T.sequence ε d) p :=
  rec.mounted.full (rec.unique false) (rec.unique true)
    (rec.flight.walk rec.base.bound) rec.capture

theorem high (on : B.sense ε e.row) (tab : ThinFace P false (d+1) e x) :
    Near.Pivots.High (T.sequence ε d) p e x := by
  constructor
  · rw [rec.size_eq]
    exact ⟨rec.flight.stop ▸ on,tab.level⟩
  intro i hi β
  change _ = ((T.spot 0).view ε).physical.A e (T.chosen true d i β)
  rw [rec.flight.start]
  exact rec.base.accurate ε tab (rec.tagged true (hi.trans_eq rec.size_eq) β) (b := false)

theorem low (on : B.sense ε f.row) (tab : ThinFace P true d f y) :
    Near.Pivots.Low (T.sequence ε d) p f y := by
  constructor
  · rw [rec.size_eq]
    exact ⟨rec.flight.stop ▸ on,tab.level⟩
  intro i hi β
  change _ = ((T.spot 0).view ε).physical.A (T.chosen false d i β) f
  rw [rec.flight.start]
  exact rec.base.accurate ε (rec.tagged false (hi.trans_eq rec.size_eq) β) tab (b := true)

end Itinerary.Tape
end GMP.Panels.FrozenChart

/-!
# An ordinary row is represented by just four ranks

This remains true for a side which crosses a shell later today.
Separation is used at the day of each old pivot, not at the
start of the batch.
-/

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

namespace Itinerary.Tape

variable (rec : T.Tape ε B ℓ P d out z p)
include rec


theorem apart (standing : B.ordinary ε d r) (hi : i < ℓ.time) (β : Fin 2) :
    h.Apart (T.chosen false d i β).row r := by
  obtain ⟨Y,after⟩ := rec.flight.step i hi
  have on := rec.flight.persists hi standing.1
  rw [after] at on
  rw [chosen,h.real_row]
  exact (T.spot i).apart_target Y β ⟨d,rec.base.bound⟩ ⟨on,standing.2⟩

theorem last (standing : B.ordinary ε d f.row) (tab : ThinFace P true d f y) :
    Near.Replay.Last (T.sequence ε d) p.1.1 f y.2 (0,0) := by
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,?_⟩
  intro i hi β
  have di := hi.trans_eq rec.size_eq
  have s := rec.mounted.records.top _ (Near.Replay.slot_lt di β)
  rw [s]
  change Near.Replay.raw (placed p false i β).2 y.2 + Near.Replay.adjust (0,0) _ =
    ((T.spot 0).view ε).physical.A (T.chosen false d i β) f
  rw [rec.flight.start,rec.base.apart ε (rec.tagged false di β) tab (rec.apart standing di β)]
  simp [Near.Replay.adjust,Near.Replay.unit]

theorem before (vx : ThinFace P false (d+1) e x) (vy : ThinFace P true d f y) :
    Near.Pivots.paired (x,y) = (T.sequence ε d).value 0 e f := by
  change _ = ((T.spot 0).view ε).physical.A e f
  rw [rec.flight.start]
  exact rec.base.entry ε vx vy

theorem after (u : B.sense ε e.row) (g : h.rank e.row = d+1)
    (v : B.sense ε f.row) (l : h.rank f.row = d) :
    (T.sequence ε d).value p.1.1.1 e f = B.table (h.upperPort e) (h.lowerPort f) := by
  rw [rec.size_eq]
  change ((T.spot ℓ.time).view ε).physical.A e f = _
  rw [rec.flight.stop]
  exact (B.view ε).adjacent (i := d) ⟨u,g⟩ ⟨v,l⟩

end Itinerary.Tape
end GMP.Panels.FrozenChart
