import Rank2.Forest.CarryStep

/-! The gain flag comes from the actual table update. A true flag
returns the trial center. A false flag carries the correction and
the updated terminal probes forward. -/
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
open Transfer Meso

abbrev Output (e : Departure s) (n : ℕ) : Bool → Wire
  | true => Point m
  | false => Parcel e n

def Checked (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (x y : Fin m → K) (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) (v u : Probe p K) (e : Departure s) :
    ∀ b, Output e n b K → Prop
  | true,t => t = y ∧ Badge.Increased C L R x y
  | false,t => ∃ S F H, Motion f j g h x y L C R e S F H ∧
      t = tuple e y F H (moveR C S R) v u

def trial (r : Registers A s d n) (q : Handler m n p s.delay)
    (e : Departure s) (Y : Code A (Point m)) : Flow A (Output e n) :=
  .keep (.seq (.pair r.held (.pair r.point Y)) (q.shift e.size e.perm))
    (.branch (.seq .snd .fst)
      (.send true (.seq .fst Y))
      (.send false (.pair (.seq .fst Y)
        (.pair (.seq .snd .snd) (carry (r.pull .fst) e (.seq .snd .snd))))))

def shiftW (f : Rates) (j : Design m n p) (a k : ℕ) :=
  Delay.shiftW f.slow f.η f.c j.step j.w m k + (1+carryW m a k)

def shiftH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (f.readH j (f.tableH j h)) (carryH m (f.tableH j h))

theorem checked {Y : Code A (Point m)}
    (hw : Watching f j r q g a c u h z x L C R v l)
    (hy : Ref g Y a y) (he : Ready o g c C R v l.u x e y) :
    Arrives g (trial r q e Y) a (Checked f j g h x y L C R v l.u e)
      (shiftW f j s.delay e.size) (shiftH f j h) := by
  obtain ⟨S,hS⟩ := he.valid.move
  have hp := hw.now.profile
  have hx := hp.point.mono hp.bound
  have ht := (he.point hp.first hp.point).mono hp.bound
  obtain ⟨b,F,hb,hq,ha,hf⟩ := hw.service.shift e.size e.perm x y S
    (hx.mono (f.h_table j h)) (ht.mono (f.h_table j h)) he.valid.scope.range hS
  have hq' := (hw.view.held.pair (hw.view.point.pair hy)).use hq
  have hf' := (hf h hp.dense hx ht).mono (f.change_table j h)
  unfold trial shiftW shiftH
  refine Arrives.keep hq' ?_
  let B := Both Flag (Change m n p e.size)
  let bF : B K := (b,F)
  have hfst : Ref g (Code.fst (A := A) (B := B)) (a,bF) a := Ref.fst ..
  have hsnd : Ref g (Code.snd (A := A) (B := B)) (a,bF) bF := Ref.snd ..
  have flag := hsnd.left
  have pos := hfst.seq hy
  refine (Flows.branch flag.meets (b := carryH m (f.tableH j h)) ?_).weaken
    (max_eq_right (Nat.zero_le _)).le
  cases b with
  | true =>
    exact Flows.send (w := 0) (pos.meets.weaken le_rfl (Nat.zero_le _))
      ⟨⟨rfl,S,hS,hb.mp rfl⟩,Nat.add_le_add_left (Nat.zero_le _) _⟩
  | false =>
    have h₀ : L*S*R = 0 := by_contra fun hh => Bool.false_ne_true (hb.mpr hh)
    obtain ⟨H,hH,hm⟩ := carried (hw.pull hfst) hsnd.right hf' ha
    refine Flows.send (i := false) (y := tuple e y F H (moveR C S R) v l.u)
      (w := carryW m s.delay e.size) ?_ ⟨⟨S,F,H,⟨hS,h₀,ha,hf',hH⟩,rfl⟩,le_rfl⟩
    exact (pair_meets pos.meets (pair_meets hsnd.right.meets hm)).weaken
      (by omega) (by omega)

end Departure
end Rank2.Forest.Epoch
