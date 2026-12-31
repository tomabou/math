import Rank2.Forest.CurtainRenew
import Rank2.Forest.EntranceStart
import Rank2.Forest.ContributeTerminals
import Rank2.Forest.ContributionRead
import Rank2.Forest.CacheSplice
import Rank2.Forest.Tariffs

/-! State of one interval. Its type describes the actual accessed
sets of columns and complementary cells. The amount charged so far
bounds both pivot counts and the length of the deferred update. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay

structure Lane (m p : ℕ) where
  origin : Memory m p
  berth : Berth m p
  book : Archive origin
  tracks : Tracks origin berth.state
  spent : ℕ
  delay : ℕ
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  [decI : DecidableEq I]
  [decJ : DecidableEq J]
  [keyI : Online.Address I]
  [keyJ : Online.Address J]
  e : I → Line m
  r : J → Fin p
  cover : Curtain berth.state e

attribute [instance] Lane.finI Lane.finJ Lane.decI Lane.decJ Lane.keyI Lane.keyJ

variable {m n p d : ℕ} {K : Type} [Field K] [DecidableEq K]

abbrev Lane.Y (s : Lane m p) := s.berth.state

structure Lane.Fits (s : Lane m p) (b : ℕ) : Prop where
  room : s.spent ≤ b
  held : s.delay ≤ s.spent
  main : Fintype.card s.I ≤ s.spent
  right : Fintype.card s.J ≤ s.spent

structure Spool (s : Lane m p) (n : ℕ) (K : Type) where
  held : Held m n p s.delay K
  C₀ : Mid m K
  R₀ : EntryTable m p K
  u : Probe p K
  U : Matrix s.I (Line m) K
  W : Matrix s.J (Fin p) K
  cloth : s.cover.wire K

def Spool.old {s : Lane m p} (l : Spool s n K) :=
  l.C₀*s.origin.forest.Q l.C₀ (l.R₀*l.u)

def normal (m h : ℕ) :=
  h + multH (8*width m) (invH (8*width m) h) h

theorem normal_le (m h : ℕ) : h ≤ normal m h := Nat.le_add_right ..

structure Valid (s : Lane m p) (single : Bool) (g : Gauge K) (c t h : ℕ)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (v : Probe p K) (l : Spool s n K) : Prop where
  safe : s.berth.Safe g c C R v
  base : Base g t l.held L C R
  reserve : Reserve s.tracks s.book l.C₀ l.R₀ C R v l.u L l.U s.e
  terminal : Terminals s.origin s.tracks.banked l.R₀ R l.W
  reduced : Reduced s.r l.W
  earlier : Small g h l.old
  right : Small g h l.R₀
  probe : Small g ((m+1)*(2*c+7)) l.u
  source : Source g h l.U
  west : Source g h l.W
  cloth : Curtain.Holds single s.cover g l.cloth l.U C (normal m h)

namespace Valid
variable {s : Lane m p} {single : Bool} {g : Gauge K} {c t h : ℕ}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {l : Spool s n K}

omit [DecidableEq K] in
theorem card_e {I : Type} [Fintype I] {e : I → Line m}
    (he : Function.Injective e) : Fintype.card I ≤ 2*m := by
  simpa only [Line,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    Fintype.card_le_of_injective _ he

theorem main (hs : Valid s single g c t h L C R v l) : Small g (normal m h) l.U := by
  have hi := card_e hs.reserve.reduced.injective
  have he : Fintype.card (Line m) = m*2 := by simp [Line]
  exact (hs.source.small hs.reserve.reduced
    (show Fintype.card s.I ≤ 8*width m by unfold width; omega)
    (by unfold width;omega)).mono (Nat.le_add_left ..)

theorem east (hs : Valid s single g c t h L C R v l) (hp : p ≤ 4*width m) :
    Small g (normal m h) l.W := by
  have hi := Fintype.card_le_of_injective _ hs.reduced.injective
  rw [Fintype.card_fin] at hi
  exact (hs.west.small hs.reduced
    (show Fintype.card s.J ≤ 8*width m by omega)
    (by rw [Fintype.card_fin];omega)).mono (Nat.le_add_left ..)

end Valid
end Rank2.Forest.Epoch
