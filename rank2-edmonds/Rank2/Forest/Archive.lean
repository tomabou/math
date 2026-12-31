import Rank2.Forest.MainSpace
import Rank2.Forest.Ballot

/-!
# Epoch records
Each initially nonzero inactive block retains one two-point discrepancy.
Each original tree retains discrepancies against at most its number of
vertices many other trees. The common probe from this boundary has its
own channel, independent of subsequent probe changes.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit PairScan
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {O Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}

structure Slip (O : Memory m p) (i j : O.nodes) where
  arm : Line m
  inside : O.forest.set i arm.1 = true
  memo : Memo (Fin p) O.forest.active (O.forest.set j)

abbrev Routes (O : Memory m p) := O.nodes → Finset O.nodes

abbrev Ticket (O : Memory m p) := Fin 2 × O.Note

structure Archive (O : Memory m p) where
  second : Fin m → Option (Ticket O)
  routes : Routes O
  third : ∀ i, ∀ j : ↥(routes i), Slip O i j.val

namespace Archive

variable (A : Archive O)

structure Full (A : Archive O) (C : Mid m K) (R : EntryTable m p K)
    (u : Probe p K) : Prop where
  absent : ∀ i, O.forest.active i = false → A.second i = none →
    ∀ j q, (C*O.forest.Q C (R*u)) (i,j) q = 0
  partners : ∀ i, O.forest.Partners C (R*u) (O.forest.inPivot i) i (A.routes i)

structure Valid (A : Archive O) (C : Mid m K) (R : EntryTable m p K)
    (u : Probe p K) : Prop where
  second : ∀ i t, A.second i = some t →
    Saved (Space.atRow C (i,t.1)) C (R*u) R t.2.2
  third : ∀ i j, Saved (detector (R*u) (O.forest.inPivot i) (A.third i j).arm * C)
    C (R*u) R (A.third i j).memo

abbrev Tests (m p : ℕ) := List (Test (Key m (Channel p) Unit))

def step (i : Fin m) : Tests m p :=
  match A.second i with
  | none => []
  | some t => t.2.2.guards (Board.port true) (rowExpr (i,t.1))

def route (i : O.nodes) (j : ↥(A.routes i)) : Tests m p :=
  (A.third i j).memo.guards (Board.port true)
    (detectorExpr Board.epoch (O.forest.inPivot i) (A.third i j).arm)

def guards : Tests m p := collect A.step ++ collect (fun i => collect (A.route i))

variable {A}

theorem steps (i : Fin m) :
    Clear (Board.place C R v u).read (A.step i) ↔
    ∀ t, A.second i = some t → Saved (Space.atRow C (i,t.1)) C (R*u) R t.2.2 := by
  unfold step
  cases ht : A.second i with
  | none => simp [Circuit.clear_nil]
  | some t =>
    simp only [Option.some.injEq,forall_eq']
    have ho := row_obs (Board.place C R v u) (i,t.1)
    exact ⟨Memo.restore ho (Board.ports true),
      fun h => Saved.retained (Board.ports true) ho h⟩

theorem routes_clear (i : O.nodes) (j : ↥(A.routes i)) :
    Clear (Board.place C R v u).read (A.route i j) ↔
      Saved (detector (R*u) (O.forest.inPivot i) (A.third i j).arm * C) C (R*u) R
        (A.third i j).memo := by
  have ho := detector_obs (Board.place C R v u) Board.epoch
    (O.forest.inPivot i) (A.third i j).arm
  rw [Board.start,Board.core] at ho
  exact ⟨Memo.restore ho (Board.ports true),
    fun h => Saved.retained (Board.ports true) ho h⟩

theorem retained :
    Clear (Board.place C R v u).read A.guards ↔ A.Valid C R u := by
  simp only [guards,clear_append,collect_clear,steps,routes_clear]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.second,h.third⟩⟩

theorem Full.weight (h : A.Full C R u) (ho : O.Original C R u) :
    Circuit.weight A.guards ≤ 330000*m := by
  have hs : Circuit.weight (collect A.step) ≤ 50000*m := by
    refine (collect_weight (c := fun _ => 50000) ?_).trans ?_
    · intro i
      unfold step
      split
      · simp
      · exact (Memo.guards_bound _ (fun _ => row_bound)).trans (by decide)
    · simp [Nat.mul_comm]
  have hp := Atlas.lists_bound ho.good.valid h.partners
  have hh : Circuit.weight (collect fun i => collect (A.route i)) ≤ 280000*m := by
    refine (collect_weight (c := fun i => (A.routes i).card*280000) ?_).trans ?_
    · intro i
      refine (collect_weight (c := fun _ => 280000) ?_).trans ?_
      · intro j
        exact (Memo.guards_bound _ (fun _ => detector_bound)).trans (by decide)
      · simp
    · rw [← Finset.sum_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hp
  rw [guards,weight_append]
  omega

end Archive
end Rank2.Forest
