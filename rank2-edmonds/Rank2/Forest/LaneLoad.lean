import Rank2.Forest.LaneStart

/-! Pack all the references needed to run the first thin pass. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Start
open Internal Space Meso Meso.Delay Code Run

variable {m n p c h t b d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {B : Berth m p} {r : EntranceLog n B}
    {A : Wire} {a : A K} {M : Held m n p 0 K} {single : Bool}
    {z : Fin d → K} {x : Fin m → K}

abbrev Input (d m n p : ℕ) :=
  Both (Point d) (Both (Point m) (Both (Tables n p m) (Expansion.Columns m p)))

def input (z : Fin d → K) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) :
    Input d m n p K := (z,x,(L,C,R),v,R*v)

def tables (d m n p : ℕ) : Code (Input d m n p) (Tables n p m) :=
  .seq (.seq .snd .snd) .fst

def columns (d m n p : ℕ) : Code (Input d m n p) (Expansion.Columns m p) :=
  .seq (.seq .snd .snd) .snd

abbrev Seed (d m n p : ℕ) :=
  Both (Input d m n p) (Mat (Line m) (Line m))

abbrev Stub (d : ℕ) (r : EntranceLog n B) :=
  Both (Seed d m n p) (Both (Held m n p 0) (Blank r))

def form (d : ℕ) (r : EntranceLog n B) : Registers (Stub d r) (lane r) d n :=
  let original : Code (Stub d r) (Input d m n p) := .seq .fst .fst
  let pair := original.seq (columns d m n p)
  let blank : Code (Stub d r) (Blank r) := .seq .snd .snd
  { grid := .seq original .fst
    point := .seq original (.seq .snd .fst)
    held := .seq .snd .fst
    probe := .seq pair .fst
    earlier := .seq pair .fst
    live := .seq pair .snd
    saved := .seq pair .snd
    main := .seq blank .fst
    west := .seq blank (.seq .snd .fst)
    old := .seq .fst .snd
    baseR := .seq original (.seq (tables d m n p) (.seq .snd .snd))
    cache := .seq blank (.seq .snd (.seq .snd .fst))
    right := .seq blank (.seq .snd (.seq .snd (.seq .snd .fst)))
    cloth := .seq blank (.seq .snd (.seq .snd (.seq .snd .snd))) }

def build (d : ℕ) (r : EntranceLog n B) : Code (Seed d m n p) ((lane r).wire d n) :=
  .keep (.pair (.seq (.seq .fst (tables d m n p)) (Delay.init m n p)) (empty _ r))
    (form d r).store

theorem formed (g : Gauge K) (z : Fin d → K) (x : Fin m → K) (r : EntranceLog n B)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (v : Probe p K) (M : Held m n p 0 K) :
    (form d r).Reads g ((input z x L C R v,C*r.home.state.forest.Q C (R*v)),M,blanks r L C R)
      z x L C R v (spool r C R v M) := by
  constructor <;> exact ⟨rfl,le_rfl,le_rfl⟩

theorem built (r : EntranceLog n B) (hn : n ≤ 4*width m)
    (hd : Dense g t L C R) (z : Fin d → K) (x : Fin m → K) (v : Probe p K) :
    ∃ M : Held m n p 0 K, Base g t M L C R ∧
    Meets ((build d r).run (height g) (input z x L C R v,C*r.home.state.forest.Q C (R*v)))
      (pack (lane r) z x L C R v (spool r C R v M)) (12*width m + emptyW m n) 0 := by
  obtain ⟨M,he,hb⟩ := init_ok hn hd
  let a : Seed d m n p K := (input z x L C R v,C*r.home.state.forest.Q C (R*v))
  have ha : Ref g (.seq .fst (tables d m n p)) a (L,C,R) := ⟨rfl,le_rfl,le_rfl⟩
  have hx := pair_meets (ha.use he) (empty_ok g a r L C R)
  exact ⟨M,hb,keep_meets hx (formed g z x r L C R v M).stored.meets⟩

end Rank2.Forest.Epoch.Start
