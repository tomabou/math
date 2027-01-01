import FastLDMI.Window.Class.Prices

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-!
# Price-indexed histories

The history and each price list are newest first. All pushes are
single constant-size allocations. A query for entries following a
cut can stop as soon as an earlier stamp is reached.
-/

structure Tape (V : Type) where
  log : List V
  rows : Signed V → List V

structure Tape.Correct (r : Tape V) (p : Keys V) (s : State V K) : Prop where
  mem : ∀ i, i ∈ r.log ↔ 0 < s.stamp i
  order : r.log.Pairwise (fun i j => s.stamp j < s.stamp i)
  index : ∀ x, r.rows x = r.log.filter (fun j => decide (x = forward p j))

namespace Tape
variable {r : Tape V}

def push (r : Tape V) (p : Keys V) (i : V) : Result (Tape V) :=
  let x := forward p i
  ⟨⟨i::r.log,Function.update r.rows x (i::r.rows x)⟩,steps [
    .read,.read,.write,.read,.read,.jump,.read,.write,.read,.read,.read,.write,.write,
    .write,.read,.read,.read,.read,.write,.write,.write,.read,.write,.write,.write]⟩

def lookup (r : Tape V) (p : Keys V) (i : V) := r.rows (against p i)

namespace Correct
variable (v : r.Correct p s)
include v

omit [Fintype V] [Field K] in
theorem congr (h : t.stamp = s.stamp) : r.Correct p t :=
  ⟨by rw [h]; exact v.mem,by rw [h]; exact v.order,v.index⟩

omit [Fintype V] [Field K] in
theorem nodup : r.log.Nodup := v.order.imp (by rintro i j n rfl;exact n.ne rfl)

omit [Fintype V] [Field K] in
theorem sub (i : V) : (r.lookup p i).Sublist r.log := by
  rw [lookup,v.index]; exact List.filter_sublist

omit [Fintype V] [Field K] in
theorem contact (g : ExactKeys p q) (i j) :
    j ∈ r.lookup p i ↔ 0 < s.stamp j ∧ q i = -q j := by
  simp [lookup,v.index,g i j,v.mem]

end Correct
end Tape

end
end FastLDMI.Gliding
