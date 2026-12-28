import GMP.Batch.Run
import GMP.Batch.Shell
import GMP.Program
import UMP.WallConcrete

/-!
# A deterministic batched solver for every finite labelled multigraph

The positive branch of each frozen HI search tabulates all walls in
postorder using Matoya's full packet constructor. Its ordered band stack
is stopped after the requested number of successful pivots. This is a
dense implementation. The unconditional theorems below concern
correctness, physical visits, search tests and catalog sizes. They make
no sparse RAM-time claim.
-/

namespace GMP.Batch

open UMP UMP.HI UMP.HI.PhaseLink.Reduced UMP.HI.Reverse
open UMP.Augment UMP.Dictionary

set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

/-- Postorder construction of the full graph of candidates and its stack. -/
def dense (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Build F n r := fun s Z a t ps =>
  let graph := Static.Join.make s Z t a ps
  let cache := Static.Packet.tabulate s Z t a graph
  let p : WallOutput s Z t a := fun H => cache.cache H.val
  ⟨p.pass ps,cache.slots,cache.rows,cache.anchors,cache.wires,cache.contacts⟩

/-- Nothing about an unobserved contact or a guessed pivot sequence is assumed. -/
theorem prepared (A : PairMatrix F r n) : Prepared A (dense F n r) := by
  intro s Z T a t ds x y h good rd hit
  have cap := Nat.le_add_right (2*n) r
  have models := Static.Join.make_models h good cap hit
  obtain ⟨localOK,_,slots,wires,rows,anchors,contacts⟩ := models.tabulated h good cap hit
  exact ⟨⟨slots,wires,rows,anchors,contacts⟩,shell rd h good cap hit localOK⟩

/-- Full runtime information on each table for a fresh start. -/
theorem measured (A : PairMatrix F r n) {s : Selection n} {a : ℕ}
    (hs : Lower A s (Driver.dist a)) (k : ℕ) :
    ∃ h : Completed A s (Cover.Blocks.active A s),
      Spec h a k (fromInput (dense F n r) A a k s) :=
  Prepared.input_spec (prepared A) hs k

def engine (A : PairMatrix F r n) := Search.withTables A (table (dense F n r) A)

theorem contract (A : PairMatrix F r n) :
    Driver.Contract A (Policy.K r) (Policy.cap r) (engine A) :=
  Prepared.contract (prepared A)

variable {m : ℕ}

def program (G : Instance (Fin n) (Fin m)) : Program G :=
  ⟨rankTest G.pack.reduced.matrix, engine G.pack.reduced.matrix⟩

theorem valid (G : Instance (Fin n) (Fin m)) : (program G).Valid :=
  ⟨fun _ _ => rankTest_iff,fun _ => contract _⟩

/-- Complete original-label solver, including the degenerate input branches. -/
def solve (G : Instance (Fin n) (Fin m)) : Selection m :=
  (program G).answer

theorem maximum (G : Instance (Fin n) (Fin m)) : G.Maximum (solve G) :=
  (valid G).maximum

end GMP.Batch
