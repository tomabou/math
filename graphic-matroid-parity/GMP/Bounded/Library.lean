import GMP.Bounded.Read
import GMP.Bounded.Update

/-!
# Operational rules for a fully checked sparse library

There is no independent charge parameter. Each rule uses the ordered
trace of the actual direct program. Every call requires a proof that
each attempted operation of this program is in its domain. Quantifying
over all physical representations prevents the transcript from depending
on stale data or on the choice of a starting address.
-/

namespace GMP.Execution.Bounded

open GMP.Cost (Sparse Backing)
open Physical (Run only)

/-- The three bodies are direct scalar code. Their only index literals
are zero and one, including all operands on unselected paths. -/
def Library (F : Type) : Prop :=
  (Direct.code (header F) = true ∧ Constants.literals (header F) = []) ∧
  (Direct.term (load F) = true ∧ Constants.term (load F) = []) ∧
  (Direct.code (update F) = true ∧ Constants.literals (update F) = [])

variable (F : Type) [Field F] [DecidableEq F]

def reserve (n : ℕ) : Run Sparse := fun z =>
  ∀ (base : ℕ) (cells : Array ℕ), cells.size = 3*n →
    let u := (header F).eval (base,n)
    (header F).Defined (base,n) ∧
      u.1.1 = base + cells.size ∧ u.1.2.1 = base ∧
      Sparse.Models z.1 (u.1.2.2.1,u.1.2.2.2,cells) ∧ u.2 = z.2

def read (x : Sparse × ℕ) : Run ℕ := fun z =>
  ∀ a : Backing, Sparse.Models x.1 a →
    (load F).Defined (a,x.2) ∧ (load F).eval (a,x.2) = z

def write (x : Sparse × ℕ × ℕ) : Run Sparse := fun z =>
  ∀ a : Backing, Sparse.Models x.1 a →
    let u := (update F).eval (a,x.2)
    (update F).Defined (a,x.2) ∧ Sparse.Models z.1 u.1 ∧ u.2 = z.2

def headerEvents : List Event :=
  [.arithmetic,.assign,.arithmetic,.assign,.assign,.arithmetic,.assign,.assign]

theorem reserve_only (n : ℕ) :
    reserve F n = only ((Table.make n).1,headerEvents) := by
  funext z
  apply propext
  constructor
  · intro ok
    let a : Array ℕ := Array.replicate (3*n) 0
    have ha : a.size = 3*n := Array.size_replicate
    obtain ⟨_,_,_,result,events⟩ := ok 0 a ha
    rw [header_run] at result events
    exact Prod.ext ((Table.realizes_make n a ha).unique result) events
  intro hz
  change ((Table.make n).1,headerEvents) = z at hz
  subst z
  intro base cells space
  dsimp only
  rw [header_run]
  exact ⟨header_domain base n,congrArg (base + ·) space.symm,rfl,
    Table.realizes_make n cells space,rfl⟩

theorem read_only (s : Sparse) (i : ℕ) :
    read F (s,i) = only (s.value i,loadEvents s.size i) := by
  funext z
  apply propext
  constructor
  · intro ok
    obtain ⟨a,ha⟩ := s.representable
    exact (load_run F ha i).symm.trans (ok a ha).2
  intro hz a ha
  exact ⟨load_domain F ha i,(load_run F ha i).trans hz⟩

theorem write_only (s : Sparse) (i v : ℕ) :
    write F (s,i,v) = only ((Table.write (s,i,v)).1,updateEvents s.size i) := by
  funext z
  apply propext
  constructor
  · intro ok
    obtain ⟨a,ha⟩ := s.representable
    obtain ⟨_,result,events⟩ := ok a ha
    obtain ⟨same,order⟩ := update_run F ha i v
    exact Prod.ext (same.unique result) (order.symm.trans events)
  intro hz
  change ((Table.write (s,i,v)).1,updateEvents s.size i) = z at hz
  subst z
  intro a ha
  exact ⟨update_domain F ha i v,update_run F ha i v⟩

end GMP.Execution.Bounded
