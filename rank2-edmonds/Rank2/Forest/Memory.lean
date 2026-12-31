import Rank2.Forest.Contract
import Rank2.Forest.Seal

/-!
# Data retained between enlargements of a restriction
The combinatorial fields are control labels. The only field-valued
objects that persist are the current point and one column combination.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit

variable {m p : ℕ} {J K : Type} [Field K] {D B : Support m}

inductive Stamp (D B : Support m) (J : Type)
  | free
  | inner (s : Seal B J)
  | outer (i j : Fin m) (c d : J) (mode : Bool)
      (hi : B i = true) (hj : D j = true) (hn : B j = false)

abbrev EntryTable (m p : ℕ) (K : Type) := Matrix (Line m) (Fin p) K
abbrev Probe (p : ℕ) (K : Type) := Matrix (Fin p) Unit K

structure Memory (m p : ℕ) where
  nodes : Type
  finite : Fintype nodes
  forest : Atlas m nodes
  cover : Charge.Covers forest
  frozen : Support m
  stamp : (i : nodes) → Stamp forest.active (forest.set i) (Fin p)
  free : ∀ i, forest.selected i = true ↔ stamp i = .free
  inside : Inside frozen forest.active
  held : ∀ i j, forest.set i j = true → frozen j = true → ∃ s, stamp i = .inner s

attribute [instance] Memory.finite

namespace Stamp

def core (C : Mid m K) (R : Matrix (Line m) J K) : Palette m J Unit K :=
  ⟨C,R,fun _ => 0⟩

def Valid (C : Mid m K) (R : Matrix (Line m) J K) : Stamp D B J → Prop
  | .free => True
  | .inner s => Circuit.Clear (core C R).read (s.guards id)
  | .outer i j c d mode _ _ _ => (outward c d i j mode).value (core C R).read ≠ 0

theorem inner_lock {C : Mid m K} {R : Matrix (Line m) J K} {s : Seal B J}
    (h : Valid (D := D) C R (.inner s)) : Permanent B C R :=
  Seal.enforce (P := core C R) (ρ := id) (fun _ => rfl) h

theorem outer_witness {C : Mid m K} {R : Matrix (Line m) J K}
    {i j : Fin m} {c d : J} {mode : Bool} {hi : B i = true} {hj : D j = true}
    {hn : B j = false} (h : Valid C R (.outer i j c d mode hi hj hn)) :
    Exterior C (actual R) i j :=
  (exterior_iff (P := core C R)).mpr ⟨c,d,mode,h⟩

end Stamp

namespace Memory

def empty (m p : ℕ) : Memory m p where
  nodes := Empty
  finite := inferInstance
  forest := {
    active := fun _ => false
    passive := fun _ => true
    blocked := fun _ => false
    set := Empty.elim
    tree := fun i => nomatch i
    selected := Empty.elim
    outPivot := Empty.elim
    inPivot := Empty.elim }
  cover := ⟨(fun i => nomatch i),(fun _ h => nomatch h),(fun i => nomatch i)⟩
  frozen := fun _ => false
  stamp := fun i => nomatch i
  free := fun i => nomatch i
  inside := fun _ h => nomatch h
  held := fun i => nomatch i

variable (Y : Memory m p)

def level (i : Fin m) : ℕ :=
  if hi : Y.forest.active i then
    Nat.log 2 (count (Y.forest.set (Y.cover.owner i hi)))
  else 0

def potential : ℕ :=
  Charge.potential (Y.cover.counts Y.frozen) + ∑ i, (Nat.log 2 m - Y.level i)

theorem potential_le : Y.potential ≤ 5*m + m * Nat.log 2 m := by
  refine Nat.add_le_add (Charge.potential_le _) ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Nat.sub_le (Nat.log 2 m) (Y.level i))

def allowance (b : ℕ) := (count Y.forest.active+1)*(2*b+7)

theorem allowance_le (b : ℕ) : Y.allowance b ≤ (m+1)*(2*b+7) :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (Charge.count_le _) _)

structure Compatible (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) : Prop where
  live : Live Y.forest.active (R*v)
  edges : ∀ i, (Y.forest.tree i).Oriented C (R*v)
  kept : ∀ i, Stamp.Valid C R (Y.stamp i)

theorem empty_compatible (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) :
    (empty m p).Compatible C R v :=
  ⟨(fun _ h => nomatch h),(fun i => nomatch i),(fun i => nomatch i)⟩

theorem empty_bound (g : Gauge K) (b : ℕ) :
    Small g ((empty m p).allowance b) (0 : Probe p K) := by
  intro i j
  have he := Nat.le_mul_of_pos_left (2*b+7)
    (Nat.succ_pos (count (empty m p).forest.active))
  exact (height_zero g).trans ((show 2 ≤ 2*b+7 by omega).trans he)

end Memory
end Rank2.Forest
