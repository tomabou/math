import Rank2.Forest.RenameStand
import Rank2.Forest.RenameRows

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.Forest.Epoch.Rename
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K I J H : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {A B : Wire} {g : Gauge K}
    {Y : Memory m p} {E : Support m} {e : I → Line m}
    {x : A K} {z : Fin d → K} {a : Fin m → K} {v : Probe p K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {l : Spool s n K}


/-- No index stored across two calls is a nested disjoint sum. -/
def lane (s : Lane m p) : Lane m p where
  origin := s.origin
  berth := s.berth
  book := s.book
  tracks := s.tracks
  spent := s.spent
  delay := s.delay
  I := Fin (Fintype.card s.I)
  J := Fin (Fintype.card s.J)
  e := s.e ∘ order s.I
  r := s.r ∘ order s.J
  cover := cover (order s.I) s.cover

def spool (l : Spool s n K) : Spool (lane s) n K where
  held := l.held
  C₀ := l.C₀
  R₀ := l.R₀
  u := l.u
  U := l.U.submatrix (order s.I) id
  W := l.W.submatrix (order s.J) id
  cloth := l.cloth

theorem fits (hf : s.Fits c) : (lane s).Fits c :=
  ⟨hf.room,hf.held,(Fintype.card_fin _).le.trans hf.main,
    (Fintype.card_fin _).le.trans hf.right⟩

theorem valid {single : Bool} (hv : Valid s single g c u h L C R v l) :
    Valid (lane s) single g c u h L C R v (spool l) where
  safe := hv.safe
  base := hv.base
  reserve :=
    { origin := hv.reserve.origin
      archive := hv.reserve.archive
      valid := hv.reserve.valid
      aligned := hv.reserve.aligned
      space := space (order s.I) hv.reserve.space
      reduced := reduced (order s.I) hv.reserve.reduced }
  terminal := terminals (order s.J) hv.terminal
  reduced := reduced (order s.J) hv.reduced
  earlier := hv.earlier
  right := hv.right
  probe := hv.probe
  source := source (order s.I) hv.source
  west := source (order s.J) hv.west
  cloth := holds (order s.I) hv.cloth

theorem sitting (hs : Sitting f j s g c u h z a L C R v l) :
    Sitting f j (lane s) g c u h z a L C R v (spool l) :=
  ⟨hs.profile,fits hs.fits,valid hs.good⟩

end Rank2.Forest.Epoch.Rename

