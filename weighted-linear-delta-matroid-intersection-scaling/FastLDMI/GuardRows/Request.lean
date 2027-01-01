import FastLDMI.GuardRows.Reindex
import FastLDMI.Window.Convoy.Book

/-! Specialize the replacement to the packet's actual axis. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable {T I W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W]
  [Field K] [DecidableEq K]

/-- The family is indexed by the axis returned by the box preparation. -/
abbrev LocalMemory (K : Type) := ∀ n, (v : Axis (Fin n)) → ForestMemory v K

def ask (w₀ : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : Distance.MatrixD (Axes T I) W)
    (x : Arbor.Store (Axes T I) K) (t : Finset T) (w : W) (r : ℕ) (mem : LocalMemory K) :
    Result (Option (Ship.Packet (Axes T I) K)) :=
  let c := Boxes.sector w₀ v B D w
  let b := Boxes.form v c.val
  match b.value with
  | none => ⟨none,c.time+b.cost+4⟩
  | some k =>
    let z := launch k.ax β B w k.out k.into x t (2*r) (mem k.n k.ax)
    ⟨some ⟨c.val,k,z.value⟩,c.time+b.cost+z.cost+64⟩

theorem ask_eq (w₀ : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : Distance.MatrixD (Axes T I) W)
    (x : Arbor.Store (Axes T I) K) (t : Finset T) (w : W) (r : ℕ) (mem : LocalMemory K) :
    ask w₀ v β B D x t w r mem = Ship.ask w₀ v β B D x t w r := by
  simp only [ask,launch_eq]
  rfl

def book (w₀ : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : Distance.MatrixD (Axes T I) W)
    (x : Arbor.Store (Axes T I) K) (t : Finset T) (F : Finset W) (σ : W → ℕ)
    (old : W → LocalMemory K) :=
  Cells.tab w₀ (Cells.ifHere F (fun i => ask w₀ v β B D x t i (σ i) (old i)) none)

theorem book_eq (w₀ : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : Distance.MatrixD (Axes T I) W)
    (x : Arbor.Store (Axes T I) K) (t : Finset T) (F : Finset W) (σ : W → ℕ)
    (old : W → LocalMemory K) :
    book w₀ v β B D x t F σ old = Convoy.book w₀ v β B D x t F σ := by
  simp only [book,ask_eq]
  rfl

end
end FastLDMI.GuardRows
