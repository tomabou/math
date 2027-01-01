import FastLDMI.Window.Foil.Marker
import FastLDMI.Window.Session.Tick

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l t : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
/-- Old slots are whole blocks of the current partition on descent.
On ascent each old slot lies inside one current block. -/
def Scope (c : Bool) (m : V → V) (C : Finset V) :=
  if c then ∀ i ∈ C, ∀ j ∈ C, m i = m j else Closed m (· ∈ C)

def Flow (c : Bool) (m g : V → V) := if c then Merges m g else Merges g m

section
omit [Fintype V] [Field K]

theorem Scope.next (z : Scope c m C) (l : Flow c m g) : Scope c g C := by
  cases c
  · exact fun i j h => (show Closed m (· ∈ C) from z) ((show Merges g m from l) h)
  exact fun i p j q => (show Merges m g from l) ((show ∀ i ∈ C, ∀ j ∈ C, m i=m j from z) i p j q)

theorem Scope.accept (z : Scope c m p.zone) (l : Scope (!c) m a.zone) (h : a.rise = c) :
    Queue.compatible a p := by
  intro _
  rw [h]
  cases c
  · exact fun i j x y => (show Closed m (· ∈ p.zone) from z)
      ((show ∀ i ∈ a.zone, ∀ j ∈ a.zone, m i=m j from l) i x j y)
  exact fun i j x y => (show Closed m (· ∈ a.zone) from l)
    ((show ∀ i ∈ p.zone, ∀ j ∈ p.zone, m i=m j from z) i x j y)

end

structure Free (c : Bool) (m : V → V) (R : V → Prop) (n b : ℕ) (s : Live V K) : Prop where
  hot : Session.Hot n b s
  past : ∀ p ∈ s.events, Scope c m p.zone
  thin : ∀ i, R i → Queue.mass s.tray.tape i ≤ 2*s.elapsed

structure Pass (c : Bool) (m g : V → V) (R T : V → Prop) (a : Slot V K) : Prop where
  side : a.rise = c
  valid : a.legal
  ready : Scope (!c) m a.zone
  done : Scope c g a.zone
  move : Flow c m g
  available : ∀ i ∈ a.zone, R i
  fits : ∀ i, T i → R i ∧ i ∉ a.zone

theorem Free.accept (y : Free c m R n b s) (q : Pass c m g R T a)
    (h : s.events.length < 10*(n+1)) : Accept n s a := by
  refine ⟨q.valid,fun p w => Scope.accept (y.past _ (List.mem_append_left _ w)) q.ready q.side,?_,?_⟩
  · intro i p; have := y.thin _ (q.available i p); omega
  simp only [Live.events,List.length_append] at h; omega

theorem Free.put (y : Free c m R n b s) (X : Matrix V V K) :
    Free c m R n b (Add.put s X) := ⟨y.hot.put _,y.past,y.thin⟩

theorem Free.used (y : Free c m R n b s) (q : Pass c m g R T a)
    (h : Raised s s' a u n b) : Free c g T n b s' := by
  refine ⟨h.hot,?_,?_⟩
  · intro p w
    rw [h.tape] at w
    rcases List.mem_cons.mp w with rfl|f
    · exact q.done
    exact (y.past _ f).next q.move
  intro i p
  obtain ⟨z,u⟩ := q.fits i p
  rw [h.tray,h.elapsed,Queue.mass_cons,if_neg u,add_zero]
  exact y.thin i z

end Spool

end
end FastLDMI.Gliding
