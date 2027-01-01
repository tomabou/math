import FastLDMI.Audit.Sites.Descriptor
import FastLDMI.Arms.TJ.Loom.Allow

/-!
A child installed in a forest carries its row pointer and its response
circuit. The list underlying `live` is this child list, even when the
two parent membership tests refer to the larger zone. All masks are
used by point tests only. The loop traverses every child address.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
structure Bundle (V K : Type) where
  rows : List V
  o : Extended.Reply V K

def Bundle.block (X : Bundle V K) : Loom.Block V K := ⟨X.rows.toFinset,X.o⟩
abbrev blocks (N : List (Bundle V K)) := N.map Bundle.block
def Ordered (d : Axis V) (N : List (Bundle V K)) := ∀ X ∈ N, Ready d X.rows

omit [Field K] in
theorem Ordered.cons {X : Bundle V K} {N : List (Bundle V K)} :
    Ordered d (X::N) ↔ Ready d X.rows ∧ Ordered d N := by
  simp only [Ordered,List.forall_mem_cons]

def strikes (s D : Finset V) (u : V → V) (X : Bundle V K) (a : ℕ) :
    List V → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i :: l =>
    let v := u i
    let b := decide (i ∈ s ∧ i ∈ D ∧ v ∈ s ∧ v ∉ X.block.zone ∧
      i ≠ X.o.pivot ∧ X.o.label i = some a)
    let w := strikes s D u X a l
    ⟨b || w.result,w.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.jump,
      .write,.write]⟩

def liveRows (s D : Finset V) (u : V → V) (X : Bundle V K) (a : ℕ) :
    Measured Bool :=
  let w := strikes s D u X a X.rows
  ⟨!(X.o.omitColumn a || w.result),w.time+
    steps [.read,.read,.jump,.read,.write,.write,.write]⟩

omit [Field K] in
theorem strikes_exact (s D : Finset V) (u : V → V) (X : Bundle V K) (a : ℕ) (l : List V) :
    strikes s D u X a l =
      ⟨l.any (fun i => decide (Loom.kill s D u X.block.zone X.o a i)),3+l.length*22⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have q : decide (i ∈ s ∧ i ∈ D ∧ u i ∈ s ∧ u i ∉ X.block.zone ∧ i ≠ X.o.pivot ∧
      X.o.label i = some a) = decide (Loom.kill s D u X.block.zone X.o a i) := by
      apply Bool.eq_iff_iff.mpr
      simp [Loom.kill,erased,and_assoc]
    simp only [strikes,ih,q,List.any_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      Nat.add_assoc]
    rfl

omit [Field K] in
theorem live_exact (s D : Finset V) (u : V → V) {X : Bundle V K} (a : ℕ)
    (e : Ready d X.rows) :
    liveRows s D u X a = Loom.live d s D u X.block.zone X.o a := by
  have q : X.rows = order d X.block.zone := e
  unfold liveRows Loom.live
  rw [strikes_exact,← q]
  simp only [steps,List.length_cons,List.length_nil]
  congr 1
  omega

end FastLDMI.Audit.Sites
