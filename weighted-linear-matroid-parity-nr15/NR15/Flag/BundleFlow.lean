import NR15.Flag.BundleAttach
import NR15.Flag.IssueScaled

/-! The accounting interface for one local change. Numerical addresses
are ordered by their arm positions, not by their values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}


def located (x : Packet) (u : Bool) (i j : ℕ) :=
  j < count x ∧ wanted x u j ∧ name x j = i

def pool (x : Packet) (u : Bool) :=
  ((range (count x)).filter (wanted x u)).image (name x)

def earlier (x : Packet) (u : Bool) (i j : ℕ) :=
  ∃ p q, located x u i p ∧ located x u j q ∧ p < q

def fresh (x : Packet) (u : Bool) (n : ℕ) :=
  (pool x u).filter (n ≤ ·)

structure Flow (x y : Packet) (u : Bool) (n : ℕ) (a : Script.Act F) : Prop where
  listed : Script.Listed a
  before : ∀ i, Script.marked a i → i ∈ pool x u
  after : ∀ i, Script.marked a i → i ∈ pool y u ∧ i < n
  retain : ∀ i ∈ pool y u, i < n → Script.marked a i
  enter : ∀ i j, Script.marked a i → Script.marked a j → earlier x u i j → Script.ahead a i j
  exit : ∀ i j, Script.ahead a i j → earlier y u i j

structure Charge (y : Packet) (u : Bool) (n : ℕ) (a : Script.Act F) (r : ℕ) : Prop where
  made : #(fresh y u n) ≤ r
  changes : Script.switches a ≤ r
  effort : Numerical.Query.charge (Script.cmds a) ≤ r

variable {x : Packet} {u : Bool}

theorem mem_pool : i ∈ pool x u ↔ ∃ j, located x u i j := by
  simp only [pool, located, mem_image, mem_filter, mem_range, and_assoc]

theorem Stores.unique_position (h : Stores d x) {k : ℕ}
    (a : located x u i j) (b : located x u i k) : j = k :=
  h.unique (mem_range.mpr a.1) (mem_range.mpr b.1) (a.2.2.trans b.2.2.symm)

theorem Stores.rise (h : Stores d x) {k l : ℕ} (a : located x u i k) (b : located x u j l)
    (r : earlier x u i j) : k < l := by
  obtain ⟨_,_,v,w,q⟩ := r
  rw [h.unique_position a v, h.unique_position b w]
  exact q

end NR15.Flag.Ordered.Bundle

