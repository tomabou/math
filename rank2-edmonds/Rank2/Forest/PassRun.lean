import Rank2.Forest.Verdict
import Rank2.Forest.Demand

/-! The complete charged pass. The branch to the next interval is
taken only after testing the numerical gain on the actual point. -/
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

namespace Outcome
open Inspection Transfer
variable {w : ℕ} {e : Badge m p} {i : Fin n}

def award (hd : 15 ≤ d) (r : Registers A s d n)
    (q : Handler m n p s.delay) (i : Fin n) (e : Badge m p) :
    Flow A (wire (s := s) n) :=
  (e.gain hd r.grid (r.depot q).base (fun _ => r.first i) r.point).bind fun _ =>
    .send gain .arg

theorem awarded (hd : 15 ≤ d) (hw : Watching f j r q g a c u h z x L C R v l)
    (he : e.Valid s.Y.forest.active (Board.place C R v l.u) (pickRow L i))
    (hb : w ≤ scan f j s) :
    Flows g (award hd r q i e) a
      (fun k b t => Verdict f j s g c u h x L C R v l.u k b (w+t))
      (secondH f j c u d h) := by
  have hp := hw.now.profile
  have ha := hp.alphabet
  have hc := hp.first.trans (hp.bound.trans
    ((f.h_table j h).trans (f.table_front j h)))
  have hg := Badge.gains hd hw.depot.base (hw.view.grid.cost ha.2) ha.1
    ((by decide : 2 ≤ 4).trans (f.fee j)) hw.low hc
    (r := fun _ => r.first i) (fun _ k => hw.first i k) he (hw.view.point.cost hp.point)
  refine (Flows.bind_same hg ?_).weaken (le_max_left ..)
  rintro _ t v ⟨⟨ht,hi⟩,hv⟩
  exact Flows.send (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ ⟨hi,ht,.inl (Nat.add_le_add hb hv)⟩

def attempt (j : Design m n p) (T : Assets f d m p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (o : Visit s.Y) :
    Flow A (wire (s := s) n) :=
  (Departure.depart j T r q o).retain.bind fun e => collect (r.pull .fst) q e .snd

theorem attempted (T : Assets f d m p)
    (hw : Watching f j r q g a c u h z x L C R v l)
    (ho : o.Valid j.single j.limit C R v l.u) (ha : o.Advance j.single j.gap)
    (hb : w ≤ ordered f j o) :
    Flows g (attempt j T r q o) a
      (fun k b t => Verdict f j s g c u h x L C R v l.u k b (w+t))
      (secondH f j c u d h) := by
  have hd := Departure.departed T hw ho (o.positive j.terms.pos ha)
  have hs := hd.save (Ref.arg g a).meets
  unfold attempt Flow.retain
  refine Flows.weaken (h := laterH f j c d h) ?_ (le_max_right ..)
  refine hs.bind ?_
  rintro e ⟨a',y⟩ t ⟨h',he,ht⟩
  change a' = a at h'
  subst a'
  have hx := collected (hw.pull (Ref.fst (B := Point m) g a y))
    (Ref.snd ..) (o := o) (e := e) ⟨ho,ha,he⟩ (Nat.add_le_add hb ht)
  exact hx.change fun _ _ _ hp => by rw [←Nat.add_assoc];exact hp

def pass (j : Design m n p) (T : Assets f d m p) (r : Registers A s d n)
    (q : Handler m n p s.delay) : Flow A (wire (s := s) n) :=
  (weigh j T r q).bind fun
    | .inl (i,e) => award T.hd r q i e
    | .inr o => (Visit.Demand.check o j.single j.gap).bind fun c =>
      if c then attempt j T r q o else .send rest r.point

theorem passed (T : Assets f d m p)
    (hw : Watching f j r q g a c u h z x L C R v l) :
    Flows g (pass j T r q) a (Verdict f j s g c u h x L C R v l.u) (peak f j c u d h) := by
  unfold pass peak
  refine (weighed T hw).bind ?_
  rintro (⟨i,e⟩|o) a' w ⟨ht,rfl⟩
  · exact awarded T.hd hw ht.1 (ht.2.trans (Nat.le_add_right ..))
  obtain ⟨hL,ho,hb⟩ := ht
  refine Flows.bind_same (Flows.weaken (Visit.Demand.checked g a' ho j.gap)
    (Nat.zero_le _)) ?_
  rintro c _ t ⟨⟨hc,rfl⟩,ht⟩
  have htot : w+t ≤ ordered f j o := by
    unfold ordered scan
    exact (Nat.add_le_add hb ht).trans_eq (add_right_comm ..)
  by_cases ha : o.Advance j.single j.gap
  · rw [ite_eq_left (hc.mpr ha)]
    exact (attempted T hw ho ha htot).change fun _ _ _ h => by rw [← Nat.add_assoc]; exact h
  rw [ite_eq_right (mt hc.mp ha)]
  exact Flows.send (w := 0) (hw.view.point.meets.weaken le_rfl (Nat.zero_le _))
    ⟨rfl,o,⟨hL,ho,ha⟩,htot⟩

end Outcome
end Rank2.Forest.Epoch
