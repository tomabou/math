import NR53.TwinCost

/-! Support lists obtained from a stream of distinct nonzero entries. Empty rows and empty columns are allowed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

open Beta TreeBasis

variable [DecidableEq Q]
def neighbors (k : P → Q) (v : P → C) (l : List P) (i : Q) :=
  (l.filter (fun z => decide (k z = i))).map v

theorem neighbor_iff {k : P → Q} {v : P → C} {l : List P} {i : Q} {j : C} :
    j ∈ neighbors k v l i ↔ ∃ e ∈ l, k e = i ∧ v e = j := by
  simp [neighbors,and_assoc]

theorem neighbors_unique {k : P → Q} {v : P → C} {l : List P}
    (nd : l.Nodup) (inj : Function.Injective (fun x => (k x,v x))) (i : Q) :
    (neighbors k v l i).Nodup := by
  apply (nd.filter _).map_on
  intro a s b t e
  exact inj (Prod.ext ((of_decide_eq_true (List.mem_filter.mp s).2).trans
    (of_decide_eq_true (List.mem_filter.mp t).2).symm) e)

theorem total {L : List Q} (nd : L.Nodup) (k : P → Q) (v : P → C) (l : List P) :
    nnz L (neighbors k v l) ≤ l.length := by
  unfold nnz
  rw [← List.sum_toFinset _ nd]
  induction l with
  | nil => simp [neighbors]
  | cons x l ih =>
    have e (i : Q) : (neighbors k v (x::l) i).length =
        (neighbors k v l i).length + if k x = i then 1 else 0 := by
      by_cases h : k x = i <;> simp [neighbors,h]
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,List.length_cons]
    split <;> omega

structure Entries (F : Type) [Field F] where
  Q : Type
  C : Type
  Y : Type
  [dq : DecidableEq Q]
  [dc : DecidableEq C]
  q : Q → ℕ
  c : C → ℕ
  iq : Function.Injective q
  ic : Function.Injective c
  M : Q → C → F
  b : Q → Y → F
  active : Q → Bool
  live : ∀ u, active u = true ↔ Beta.Live b u
  l : List (Q × C)
  nd : l.Nodup
  iff : ∀ i j, (i,j) ∈ l ↔ M i j ≠ 0
attribute [instance] Entries.dc Entries.dq

namespace Entries
variable (s : Entries F)

def row := neighbors Prod.fst Prod.snd s.l
def column := neighbors Prod.snd Prod.fst s.l
def retain (u : s.Q) : Option (ActiveRows s.b id) :=
  if h : s.active u then some ⟨u,(s.live u).mp h⟩ else none
def D (v : s.C) := (s.column v).filterMap s.retain

omit [DecidableEq F] in
theorem retain_iff (i : s.Q) (a : ActiveRows s.b id) :
    s.retain i = some a ↔ i = a.val := by
  have h : s.active a.val = true := (s.live _).mpr a.property
  by_cases e : i = a.val
  · subst i;simp [retain,h]
  · simp [retain,e,Subtype.ext_iff]

omit [DecidableEq F] in
theorem rows (i : s.Q) : (s.row i).Nodup ∧ ∀ j, j ∈ s.row i ↔ s.M i j ≠ 0 := by
  refine ⟨neighbors_unique s.nd (fun _ _ h => h) i,fun j => ?_⟩
  rw [row,neighbor_iff]
  simpa only [Prod.exists,exists_and_right,exists_eq_right,exists_eq_right_right]
    using s.iff i j

omit [DecidableEq F] in
theorem columns :
    HubCut.Supports (Beta.restrict s.M id s.b) s.D := by
  constructor
  · intro x
    have n : (s.column x).Nodup :=
      neighbors_unique s.nd (fun _ _ h => Prod.swap_injective h) x
    apply List.Nodup.filterMap _ n
    intro i j a b c
    exact ((s.retain_iff i a).mp b).trans ((s.retain_iff j a).mp c).symm
  · intro x u
    simp only [D,List.mem_filterMap,s.retain_iff,exists_eq_right]
    rw [column,neighbor_iff]
    simp [s.iff,Beta.restrict]

end Entries

end NR53.Transfer
