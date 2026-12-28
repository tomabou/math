import GMP.Near.Bins.Gather

/-!
# Ordinary-list setup from the union graph

Each registration reads the four ranks of its row once.
Only the graph, the epoch-independent directory and the payload
are retained. The bound includes all initial cursor potential.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E : Type}

def bootstrap (v : Feed × E) : Run (Graph × Memory E) :=
  Cost.bind (gather v.1) fun s => keep v.1.1.1 (beginBatch (s,v.2))

theorem checkedBootstrap : Checked Bit (bootstrap (E := E)) := by
  have mv : Move Bit (fun z : E × Feed × File => (z.2.1.1.1,z.2.2,z.1)) := by
    certify_cost
  exact .pipe (.input .swap (.frame checkedGather)) (.input mv (.frame checkedBeginBatch))

def overhead (y : Feed) :=
  let N := count y.1.1+1
  let p := y.2.2
  y.1.1.2.2.size+N+y.2.1+N*(p*p*p*p)+1

theorem Records.overhead {s : File} {y : Feed} (h : Records y s) :
    startSize s = overhead y := by
  unfold startSize size bins volume owners range parts
  rw [h.length,h.header]
  rfl

def Booted (y : Feed) (S : Snapshot E) (c : Cuts) (m : Memory E) :=
  Records y (file (home m)) ∧ Primed (file (home m)) S c m

theorem bootstrap_spec (A : ℕ) : ∃ C, ∀ y (S : Snapshot E) c e,
    Suitable y → S.valid e →
    let z := bootstrap (y,e)
    z.1.1 = y.1.1 ∧ z.1.2.1.2 = e ∧ Booted y S c z.1.2 ∧
      z.2+memoryBank S A z.1.2 ≤ S.bank e+C*overhead y := by
  obtain ⟨G,gathering⟩ := gather_spec
  obtain ⟨H,setup⟩ := beginBatch_spec (E := E) A
  refine ⟨G+H+1,?_⟩
  intro y S c e suitable valid
  obtain ⟨h,bound⟩ := gathering y
  obtain ⟨primed,eq,time⟩ := setup _ S c e (h.good suitable) valid
  rw [h.overhead] at time
  have large : y.1.1.2.2.size+1 ≤ overhead y := by simp only [overhead]; omega
  have paid := bound.trans (Nat.mul_le_mul_left _ large)
  simp only [bootstrap,Cost.bind,keep]
  refine ⟨trivial,eq,⟨?_,?_⟩,?_⟩
  · rw [primed.file]
    exact h
  · rw [primed.file]
    exact primed
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

end GMP.Near.Bins
