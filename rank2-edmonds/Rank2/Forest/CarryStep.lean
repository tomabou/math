import Rank2.Forest.Quiet
import Rank2.Meso.Append
import Rank2.Meso.CarryProbe

/-! Append the actual correction and update the two column images.
The result is suitable for either materialization or a further
thin step. No shifted table is inferred for free from its factors. -/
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

namespace Departure
open Component Transfer Meso

def perm (e : Departure s) : Fin e.size ↪ Fin m := points e.flight.scope

abbrev Updated (e : Departure s) (n : ℕ) :=
  Both (Held m n p (s.delay+e.size)) (Rebuild.Images m)

abbrev Parcel (e : Departure s) (n : ℕ) :=
  Both (Point m) (Both (Change m n p e.size) (Updated e n))

def tuple (e : Departure s) (y : Fin m → K) (F : Change m n p e.size K)
    (H : Held m n p (s.delay+e.size) K) (R : EntryTable m p K) (v u : Probe p K) :
    Parcel e n K := (y,F,H,R*v,R*u)

def carry (r : Registers A s d n) (e : Departure s)
    (g : Code A (Change m n p e.size)) : Code A (Updated e n) :=
  .pair (.seq (.pair r.held g) (Delay.append m n p s.delay e.size))
    (.pair (.seq (.pair g r.live) (Cache.probe n p e.perm))
      (.seq (.pair g r.saved) (Cache.probe n p e.perm)))

def carryW (m a k : ℕ) :=
  200*width m*width (a+k) + (80*width m*width k + 80*width m*width k)

def carryH (m t : ℕ) := max t (Delay.entryH m t)

theorem carried {w : Code A (Change m n p e.size)}
    (hw : Watching f j r q g a c u h z x L C R v l)
    (hr : Ref g w a F) (hf : Low g (f.tableH j h) (Change m n p e.size) F)
    (ha : Applied L C R S e.perm x y F) :
    ∃ H, Base g (f.tableH j h) H (moveL C S L) (advance C S) (moveR C S R) ∧
      Meets ((carry r e w).run (height g) a) (H,moveR C S R*v,moveR C S R*l.u)
        (carryW m s.delay e.size) (carryH m (f.tableH j h)) := by
  obtain ⟨H,hH,hb⟩ := applied_ok j.left j.right hw.now.good.base hf ha
  have hu := (hw.view.held.pair hr).use hH
  have hv := (hr.pair hw.view.live).use (Cache.probe_ok ha hf hw.now.image)
  have hv' := (hr.pair hw.view.saved).use (Cache.probe_ok ha hf hw.now.saved)
  have ht : e.size ≤ m := Charge.count_le _
  refine ⟨H,hb,(pair_meets hu (pair_meets hv hv')).weaken le_rfl ?_⟩
  rw [max_self,carryH]
  unfold Delay.entryH
  gcongr

structure Motion (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (x y : Fin m → K) (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) (e : Departure s) (S : Mid m K)
    (F : Change m n p e.size K) (H : Held m n p (s.delay+e.size) K) : Prop where
  target : Resolves C (Pencil.scales (y-x)) S
  zero : L*S*R = 0
  applied : Applied L C R S e.perm x y F
  bounded : Low g (f.tableH j h) (Change m n p e.size) F
  base : Base g (f.tableH j h) H (moveL C S L) (advance C S) (moveR C S R)

omit [DecidableEq K] in
theorem Motion.quiet (hm : Motion f j g h x y L C R e S F H) :
    Quiet x L C R y (moveL C S L) (advance C S) (moveR C S R) :=
  ⟨S,hm.target,hm.zero,rfl,rfl,rfl⟩

omit [DecidableEq K] in
theorem Motion.moved (hm : Motion f j g h x y L C R e S F H)
    (he : Ready o g c C R v l.u x e y) :
    e.flight.Movement C (advance C S) R (moveR C S R) v l.u (s.guards e.anchors) :=
  he.valid.result _ _ ⟨S,hm.target,Board.shifted ..⟩

end Departure
end Rank2.Forest.Epoch
