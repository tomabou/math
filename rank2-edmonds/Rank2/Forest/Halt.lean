import Rank2.Forest.Credit

/-! Terminal semantics shared by the numerical phase and the
stationary restriction. A gain also certifies impossibility of
that branch when the left terminal space has dimension zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Loop
open Internal Space Meso Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {t : Scene m p} {T : Assets f d m p}
    {e : Departure s} {o : Visit s.Y} {y : Fin m → K}
    {Y Z : Memory m p} {r : Option (Memory m p)}


abbrev Closing (m n p : ℕ) := Both (Tables n p m) (Station.Center m p)

abbrev End (n : ℕ) : Option (Memory m p) → Wire
  | none => Point m
  | some _ => Closing m n p

structure Halt (j : Design m n p) (g : Gauge K) (c u : ℕ)
    (Y Z : Memory m p) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (a : Closing m n p K) : Prop where
  quiet : Quiet x L C R a.2.1 a.1.1 a.1.2.1 a.1.2.2
  fresh : ∀ i, height g (a.2.1 i) ≤ max c (height g (x i))
  bounded : Stage.Bounded g u a.2.1
  active : Inside Y.forest.active Z.forest.active
  decreases : Z.potential ≤ Y.potential
  prepared : Z.Prepared a.1.2.1 a.1.2.2 a.2.2
  small : Small g (Z.allowance c) (Matrix.of a.2.2)
  first : Matrix.of a.1.1 * Z.forest.Q a.1.2.1 (Matrix.of a.1.2.2 * Matrix.of a.2.2) = 0
  report : ∃ o : Visit Z, ∃ v, o.Valid j.single j.limit a.1.2.1 a.1.2.2 a.2.2 v ∧
    ¬o.Advance j.single j.gap

def Final (j : Design m n p) (g : Gauge K) (c u : ℕ) (Y : Memory m p)
    (x : Fin m → K) (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) : ∀ t : Option (Memory m p), End n t K → Prop
  | none,y => Badge.Increased C L R x y ∧ Stage.Bounded g (u+c+3) y
  | some Z,a => Halt j g c u Y Z x L C R a

def Goal (b : ℕ) (j : Design m n p) (g : Gauge K) (c u : ℕ)
    (t : Scene m p) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (r : Option (Memory m p)) (a : End n r K)
    (w : ℕ) :=
  Final j g c u t.Y x L C R r a ∧ w ≤ credit b j t + quota b j t.Y r

variable {a : End n r K} {L' : Matrix (Fin n) (Line m) K}
    {C' : Mid m K} {R' : EntryTable m p K}

omit [DecidableEq K] in
theorem Final.earlier (ha : Final j g c u Z y L' C' R' r a)
    (hq : Quiet x L C R y L' C' R') (hf : ∀ i, height g (y i) ≤ max c (height g (x i)))
    (he : Inside Y.forest.active Z.forest.active) (hd : Z.potential ≤ Y.potential) :
    Final j g c u Y x L C R r a := by
  cases r with
  | none => exact ⟨hq.gain ha.1,ha.2⟩
  | some W =>
    exact ⟨hq.join ha.quiet,fun i => (ha.fresh i).trans (max_le (le_max_left ..) (hf i)),
      ha.bounded,fun i hi => ha.active i (he i hi),ha.decreases.trans hd,ha.prepared,
      ha.small,ha.first,ha.report⟩

omit [DecidableEq K] in
theorem Final.decreases (ha : Final j g c u Y x L C R r a) :
    ∀ W, r = some W → W.potential ≤ Y.potential := by
  rintro W rfl
  exact ha.decreases

theorem finished (hs : Sitting f j s g c u h z x L C R v l)
    (ho : Outcome.Complete j s L C R v l.u o) :
    Final j g c u s.Y x L C R (some s.Y) ((L,C,R),x,v) :=
  ⟨Quiet.self ..,fun _ => le_max_right ..,hs.profile.point,fun _ hi => hi,le_rfl,
    hs.good.safe.prepared,hs.good.safe.probe,ho.1,o,l.u,ho.2⟩

end Rank2.Forest.Epoch.Loop

