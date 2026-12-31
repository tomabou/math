import Rank2.Internal.SeatHandle

/-! Fetch only the two-column source and the requested square block,
together with a saved center whose vacant entries have been zeroed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K}
open Code
variable [DecidableEq K] {v : Cache k N K} {z : Values k K} {u : Fin d → K} {A₀ : Wire}

abbrev Panel (d k : ℕ) := Station.Input d (slots k) 2

abbrev Placement (m k : ℕ) := Layout m (slots k) × Area m

def dispatch (a : Shelf m k) (t : Handle m) (S : Area m) (d N : ℕ) :
    Large.Flow (Input d m k N) (Input d m k N) (Placement m k) :=
  Layout.Seat.deliver (strip k) (a.old t).table (a.item t.key).offset t.part S

def fetch (a : Shelf m k) (t : Handle m) (s : Layout m (slots k)) (d N : ℕ) :
    Code (Input d m k N) (Panel d k) :=
    .pair (.seq .fst .fst)
      (.pair (s.readCore (.seq .fst (.seq .snd .fst)))
        (.pair (s.readRight (.seq .fst (.seq .snd .snd)))
          (copy (a.old t).table (a.home t) d N)))

def prepare (a : Shelf m k) (t : Handle m) (S : Area m) (d N : ℕ) :
    Code (Input d m k N) (Panel d k) :=
  (a.dispatch t S d N).route fun L => a.fetch t L.1 d N

def offset (a : Shelf m k) (t : Handle m) (v : Cache k N K) :=
  (a.old t).table.clean (v (pos N (a.home t))).1

def side (a : Shelf m k) (t : Handle m) (v : Cache k N K) := (v (pos N (a.home t))).2

def shown (a : Shelf m k) (t : Handle m) (S : Area m) (u : Fin d → K)
    (B : Mid m K) (D : EntryTable m 2 K) (v : Cache k N K) : Panel d k K :=
  (u,(a.proposed t S).core B,(a.proposed t S).right D,a.offset t v,a.side t v)

def fetchW (k : ℕ) :=
  (0+(matCost (slots k*2) (slots k*2) (0+4) +
    (matCost (slots k*2) 2 (0+4)+(slots k*6+2))))

def readW (k : ℕ) :=
  Layout.Seat.fee (slots k) (strip k) + fetchW k + (Meter.cost k + Meter.issueW k)

theorem dispatch_ok (hr : a.Ready t S) (g : Gauge K) (x : Input d m k N K) :
    Large.Flow.Holds (a.dispatch t S d N) (height g) x x
      (a.proposed t S,piece t S) (Layout.Seat.fee (slots k) (strip k)) 0 :=
  Layout.Seat.deliver_ok g x (a.old t).table (hr.valid.length _ hr.ok.key) hr.size

theorem fetch_ok (hr : a.Ready t S) (hv : Synced g h B D a v)
    (hh : 2 ≤ h) (hb : Small g h B) (hd : Small g h D) (u : Fin d → K) :
    Meets ((a.fetch t (a.proposed t S) d N).run (height g) ((u,B,D),v))
      (a.shown t S u B D v) (fetchW k) h ∧
    Small g h ((a.proposed t S).core B) ∧ Small g h ((a.proposed t S).right D) ∧
    Square.Held g h (a.old t).mem ((a.proposed t S).core B) ((a.proposed t S).right D)
      (a.offset t v) (a.side t v) := by
  have hx : Layout.Parked g h (a.old t).table (a.old t).mem B D
      (v (pos N (a.home t))).1 (a.side t v) := hv _ hr.before hr.saved
  have hc := (a.proposed t S).core_ok (show Cost g (.seq .fst (.seq .snd .fst) :
    Code (Input d m k N) (Mat (Line m) (Line m))) ((u,B,D),v) B 0 h from
      ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩) hh
  have he := (a.proposed t S).right_ok (show Cost g (.seq .fst (.seq .snd .snd) :
    Code (Input d m k N) (Mat (Line m) (Fin 2))) ((u,B,D),v) D 0 h from
      ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hd⟩) hh
  rw [Fintype.card_fin] at he
  have hu : Meets ((.seq .fst .fst : Code (Input d m k N) (Point d)).run (height g)
    ((u,B,D),v)) u 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hz := copy_ok (g:=g) (i:=a.home t) (s:=(a.old t).table)
    (d:=d) (m:=m) (u,B,D) v
  exact ⟨(pair_meets hu (pair_meets hc.run (pair_meets he.run hz))).weaken le_rfl (by omega),
    hc.low,he.low,Square.parked.mp (hx.enlarge hh hr.larger.1)⟩

theorem prepare_ok (hr : a.Ready t S) (hv : Synced g h B D a v)
    (hh : 2 ≤ h) (hb : Small g h B) (hd : Small g h D) (u : Fin d → K) :
    Meets ((a.prepare t S d N).run (height g) ((u,B,D),v))
      (a.shown t S u B D v) (readW k) h ∧
    Small g h ((a.proposed t S).core B) ∧ Small g h ((a.proposed t S).right D) ∧
    Square.Held g h (a.old t).mem ((a.proposed t S).core B) ((a.proposed t S).right D)
      (a.offset t v) (a.side t v) := by
  obtain ⟨hc,hc'⟩ := fetch_ok hr hv hh hb hd u
  have ha := dispatch_ok (N:=N) hr g ((u,B,D),v)
  exact ⟨(ha.route hc).weaken (Nat.le_add_right ..) (by omega),hc'⟩

end Shelf
end Rank2.Local.History
