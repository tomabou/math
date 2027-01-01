import FastLDMI.Window.Earliest

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {a : Option V} {n : ℕ}
  (p : R.Ready D)

namespace Ready
include p

theorem attach (h : R.active i) (m : R.within D i d)
    (l : Link (table D) (R.cold D) (twins d) (place D (R.read i)) b)
    (r : R.earlier D e (R.stamp j)) (q : R.before i (R.stamp j))
    (t : R.Front D b (some j)) :
    Append (table D) (R.cold D) (twins e) (twins d) (place D D.c) (place D (R.read j))
      (place D (R.read i)) b :=
  { l with
    plus := fun _ _ a b => a.plus b
    silent := fun _ w => p.later r w (fun y z => (q i y rfl).not_ge z)
    blank := p.absent t
    pair := fun _ _ z x s w => p.quiet h m s w r q z x
    enters := ⟨_,t.seen,fun _ w => p.predecessor h m l r q w t⟩ }

theorem reach (h : R.active i) (k : R.Enabled P (R.stamp i)) :
    ∃ d, R.Reached D P i d := by
  generalize eq : R.stamp i = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    obtain ⟨a,z,q,d,m,u⟩ := p.witness i h
    obtain ⟨b,y⟩ := beacon (table_alt p.alt) ((route ..).mpr u)
    have g := y.link (p.old h m)
    have e := m.subset.trans (k i h le_rfl)
    obtain ⟨a,t,l⟩ := first q z (b := b) (by rw [y.signal]; exact one_ne_zero)
    cases a with
    | none =>
      exact ⟨d,e,fun t x => ⟨_,h,le_rfl,m t x⟩,g.start (table_alt p.alt) t.seen⟩
    | some j =>
      have lt : R.stamp j < R.stamp i := l i h rfl
      obtain ⟨w,v⟩ := ih _ (lt.trans_eq eq) t.pos
        (fun _ a b => k _ a (b.trans lt.le)) rfl
      refine ⟨w ∪ d,union_subset v.subset e,v.covers.extend h lt.le m,?_⟩
      rw [double_union]
      exact (p.attach h m g v.covers l t).trail v.trail (table_alt p.alt)

theorem visible (h : R.active i) (k : R.Enabled P (R.stamp i)) (v : Settled M s P) :
    s.detects (R.read i) := by
  obtain ⟨d,w⟩ := p.reach h k
  exact v.detects_all w.subset ((route ..).mp w.trail.wires)

end Ready

end Roster

end
end FastLDMI.Gliding
