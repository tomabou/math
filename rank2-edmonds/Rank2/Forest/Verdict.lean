import Rank2.Forest.TrialRun

/-! The three outcomes of a pass. The excess work of a positive
pass, including the jobs selected in the internal scan, is recorded
until the contraction budget becomes known. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {A D : Wire} {a : A K} {b : D K} {r : Registers A s d n}
    {q : Handler m n p s.delay}
    {e : Departure s} {o : Visit s.Y} {y : Fin m → K} {S : Mid m K}
    {F : Change m n p e.size K} {H : Held m n p (s.delay+e.size) K}

inductive Outcome (s : Lane m p)
  | gain
  | rest
  | moved (e : Departure s)

namespace Outcome
open Inspection Transfer

abbrev wire (n : ℕ) : Outcome s → Wire
  | gain => Point m
  | rest => Point m
  | moved e => e.Parcel n

def scan (f : Rates) (j : Design m n p) (s : Lane m p) :=
  scanW f j (Fintype.card s.I) + 24*width m

def ordered (f : Rates) (j : Design m n p) (o : Visit s.Y) :=
  scan f j s + internal f j s.Y o

def first (f : Rates) (j : Design m n p) (s : Lane m p) :=
  scan f j s + (Badge.improveW (f.charge j) + m*7)

def continued (f : Rates) (j : Design m n p) (o : Visit s.Y) (e : Departure s) :=
  ordered f j o + (e.expense f j o + Departure.shiftW f j s.delay e.size)

structure Positive (j : Design m n p) (g : Gauge K) (c : ℕ)
    (x : Fin m → K) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) (o : Visit s.Y) (e : Departure s) (y : Fin m → K) : Prop where
  visit : o.Valid j.single j.limit C R v u
  advance : o.Advance j.single j.gap
  departure : Departure.Ready o g c C R v u x e y

def Complete (j : Design m n p) (s : Lane m p)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) (v u : Probe p K) (o : Visit s.Y) :=
  L*s.Y.forest.Q C (R*v) = 0 ∧ o.Valid j.single j.limit C R v u ∧
    ¬o.Advance j.single j.gap

def Verdict (f : Rates) (j : Design m n p) (s : Lane m p)
    (g : Gauge K) (c u h : ℕ) (x : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) (v u₀ : Probe p K) : ∀ k : Outcome s, wire n k K → ℕ → Prop
  | gain,y,w => Badge.Increased C L R x y ∧ Stage.Bounded g (u+c+3) y ∧
      (w ≤ first f j s ∨ ∃ (o : Visit s.Y) (e : Departure s), Positive j g c x C R v u₀ o e y ∧
        w ≤ continued f j o e)
  | rest,y,w => y = x ∧ ∃ o, Complete j s L C R v u₀ o ∧ w ≤ ordered f j o
  | moved e,a,w => ∃ o y S F H, Positive j g c x C R v u₀ o e y ∧
      Departure.Motion f j g h x y L C R e S F H ∧
      a = e.tuple y F H (moveR C S R) v u₀ ∧ w ≤ continued f j o e

def laterH (f : Rates) (j : Design m n p) (c d h : ℕ) :=
  max (Departure.peak f j c d h) (Departure.shiftH f j h)

def secondH (f : Rates) (j : Design m n p) (c u d h : ℕ) :=
  max (Start.rewardH (f.front j h) u c) (laterH f j c d h)

def peak (f : Rates) (j : Design m n p) (c u d h : ℕ) :=
  max (weightH f j c d h) (secondH f j c u d h)

variable {w : ℕ}

def collect (r : Registers A s d n) (q : Handler m n p s.delay)
    (e : Departure s) (Y : Code A (Point m)) : Flow A (wire (s := s) n) :=
  (Departure.trial r q e Y).bind fun
    | true => .send gain .arg
    | false => .send (moved e) .arg

theorem collected {Y : Code A (Point m)}
    (hw : Watching f j r q g a c u h z x L C R v l)
    (hy : Ref g Y a y)
    (he : Positive j g c x C R v l.u o e y)
    (hw' : w ≤ ordered f j o + e.expense f j o) :
    Flows g (collect r q e Y) a
      (fun k b t => Verdict f j s g c u h x L C R v l.u k b (w+t))
      (Departure.shiftH f j h) := by
  have ha := hw.now.profile
  have hs := he.departure.point ha.first ha.point
  refine Flows.bind_same (Departure.checked hw hy he.departure) ?_
  rintro (_|_) b t ⟨hb,ht⟩
  · obtain ⟨S,F,H,hM,hB⟩ := hb
    refine Flows.send (w := 0) ((Ref.arg g b).meets.weaken le_rfl (Nat.zero_le _)) ?_
    exact ⟨o,y,S,F,H,he,hM,hB,(Nat.add_le_add hw' ht).trans_eq (Nat.add_assoc ..)⟩
  obtain ⟨hv,hg⟩ := hb
  change b = y at hv
  subst b
  refine Flows.send (w := 0) ((Ref.arg (A := Point m) g y).meets.weaken le_rfl (Nat.zero_le _)) ?_
  exact ⟨hg,hs.mono (by omega),.inr ⟨o,e,he,(Nat.add_le_add hw' ht).trans_eq (Nat.add_assoc ..)⟩⟩

end Outcome
end Rank2.Forest.Epoch
