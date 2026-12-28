import GMP.Near.Prefix.Colors

/-!
# The bottom layer of single entries

The reader returns zero for a deleted entry, and one plus the
original row index otherwise. No initialization of sublists beyond
the two cursor positions per bin is needed.
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit

variable {E : Type}

def single (a : Reader E) (x : E × ℕ) : Run (E × Pair) :=
  Cost.bind (a.read x) fun i => ret (x.1,i,0)

theorem checkedSingle (a : Reader E) : Checked Bit (single a) := by
  have mv : Move Bit (fun z : (E × ℕ) × ℕ => (z.1.1,z.2,(0 : ℕ))) := by certify_cost
  exact .bind a.check (.value mv)

def atoms (p : Palette E) (a : Reader E) : Backend E where
  same := p.row.compare.run
  checkedSame := p.row.compare.check
  get := single a
  checkedGet := checkedSingle a

def Singles (a : Reader E) (W : World E) :=
  ∀ e, W.valid e → ∀ j, j < W.count → ∀ i, W.member j i ↔ (a.read (e,j)).1 = i+1

def ReadBound (a : Reader E) (C : ℕ) := ∀ x, (a.read x).2 ≤ C

variable {W : World E} {p : Palette E} {a : Reader E} {C n : ℕ} {key : ℕ → ℕ}

theorem read_bound (a : Reader E) : ∃ C, ReadBound a C := a.formula.bounded

theorem Singles.answer (h : Singles a W) {e} (ok : W.valid e) {j} (lt : j < W.count) :
    Describes W.color (W.member j) ((a.read (e,j)).1,0) := by
  have eq := h e ok j lt
  cases k : (a.read (e,j)).1 with
  | zero =>
    exact .empty (fun i m => Nat.succ_ne_zero i (((eq i).mp m).symm.trans k))
  | succ i =>
    refine .mono ((eq i).mpr k) ?_
    intro j hj
    exact congrArg W.color (Nat.succ.inj (((eq j).mp hj).symm.trans k))

theorem atom_laws (h : Singles a W) (colors : Colors p W n key) (bd : ReadBound a C) :
    Laws (atoms p a) W (C+1) := by
  refine ⟨colors.compare,?_⟩
  intro e ok j lt
  have := bd (e,j)
  simp only [atoms,single,Cost.bind,ret]
  exact ⟨ok,h.answer ok lt,by omega⟩

end GMP.Near.Prefix
