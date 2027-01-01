import FastLDMI.Tier.Trial.Equality

/-!
# Starting the independent branch test

The clipped matrix is for the proof only. The main execution never
allocates one matrix per branch. Its active block already equals the
active block in the actual computation.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}


def clip (C : Fin m → Prop) (B : Sq K m) : Sq K m := by
  classical
  exact Matrix.of fun i j => if C i ∧ C j then B i j else 0

def subcore (C : Fin m → Prop) (G : Sq K (m+n)) :=
  clip C (core (Pending.decode G))

def trim (C : Fin m → Prop) (G : Sq K (m+n)) : Sq K (m+n) :=
  (Frontier.pad (Fin n) (subcore C G)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem trim_decode (C : Fin m → Prop) (G : Sq K (m+n)) :
    Pending.decode (trim C G) = Frontier.pad (Fin n) (subcore C G) := by
  ext
  simp [trim,Pending.decode]

theorem clip_alt (C : Fin m → Prop) (a : Alt B) : Alt (clip C B) := by
  classical
  constructor
  · intro i; simp [clip,a.diag]
  intro i j; by_cases h : C i ∧ C j
  · simp [clip,h.1,h.2,a.skew i j]
  simp [clip,h,mt And.symm h]

theorem trim_same (C : Fin m → Prop) (G : Sq K (m+n)) :
    EqualOn (active C ∅) (Pending.decode G) (Pending.decode (trim C G)) := by
  rw [trim_decode]
  rintro (i|i) (j|j) p q
  · exact (if_pos ⟨p,q⟩).symm
  · exact (notMem_empty j q).elim
  · exact (notMem_empty i p).elim
  exact (notMem_empty i p).elim

theorem trim_zero (C : Fin m → Prop) (G : Sq K (m+n)) (u : Fin n) :
    FreeAt (Pending.decode (trim C G)) u := by
  rw [trim_decode]
  rintro (i|i) <;> rfl

theorem trim_free (C : Fin m → Prop) (G : Sq K (m+n)) : FreeOff C (trim C G) := by
  unfold FreeOff
  rw [trim_decode]
  rintro (i|i) h (j|j)
  · exact if_neg fun p => h p.1
  · rfl
  · rfl
  rfl

theorem trim_pull (C : Fin m → Prop) (p : Alt G) :
    Pull (Pending.decode (trim C G)) ∅ (slide (-(subcore C G))) := by
  rw [trim_decode]
  exact Pull.pad _ (clip_alt _ (core_alt (Pending.decode_alt p)))

def observation (e : V ≃ Fin m) (s : Traverse.Entry V K) (G : Sq K (m+n)) :=
  turn K {e s.item.hub} * slide (-(subcore (Trial.region e s) G))

omit [Fintype V] [DecidableEq V] in
theorem trial_eq (e : V ≃ Fin m) (s : Traverse.Entry V K) (G : Sq K (m+n)) :
    Stream.trial e s (trim (Trial.region e s) G) = observation e s G := by
  rw [Stream.trial,trim_decode]
  rfl

theorem start (r : Axis V) (e : V ≃ Fin m) (b : Good s) (p : Alt G)
    (d : FreeAt (Pending.decode G) w) (q : FreeAt (Pending.decode G) u) (g : u ≠ w) :
    Shadow (Trial.region e s) {u} (applyList G (tick r e s w u))
      (applyList (trim (Trial.region e s) G) (tick r e s w u))
      (observation e s G * motion e s) := by
  let C := Trial.region e s
  have h := localize e b
  have a := trim_pull C p
  have i := trim_zero C G w
  have j := trim_zero C G u
  refine ⟨?_,(trim_free C G).preserve b h r w u,?_⟩
  · rw [← trial_eq]
    exact (tick_pull r e b a (notMem_empty w) (by simp [g]) j).2
  exact (inside b h r (trim_same C G) (Pending.decode_alt p) a.alt d q i j).aux
    (by simp)

end
end FastLDMI.Tier.Trial
