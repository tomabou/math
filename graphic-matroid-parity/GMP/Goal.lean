import GMP.Reduction.Array.Input
import GMP.Time.Input

/-!
# Uniform scalar-cost statement for graphic matroid parity

Input is a vertex count and four endpoint cells per original label.
A result is an explicit Boolean mask in the original order. The only
operational object quantified before the graph dimensions is a checked
program in the deterministic arithmetic and comparison language. Its
value and its cost are projections of one and the same terminating run.
-/

namespace GMP

abbrev Input := Reduction.ArrayCode.Input
abbrev encode {n m : ℕ} := @Reduction.ArrayCode.encode n m
abbrev Solver := Cost.Routine (ZMod 2) Input (Array Bool)

variable {n m : ℕ}

/-- Interpretation of a returned mask. This is used by the specification. -/
def decode (m : ℕ) (mask : Array Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => mask[i.val]?.getD false

@[simp] theorem mem_decode (a : Array Bool) (i : Fin m) :
    i ∈ decode m a ↔ a[i.val]?.getD false = true := by simp [decode]

def mask (s : Finset (Fin m)) : Array Bool :=
  Array.ofFn fun i => decide (i ∈ s)

@[simp] theorem size_mask (s : Finset (Fin m)) : (mask s).size = m := by simp [mask]

@[simp] theorem decode_mask (s : Finset (Fin m)) : decode m (mask s) = s := by
  ext i
  rw [mem_decode, Array.getElem?_eq_getElem (by simp)]
  simp [mask]

/-- Only the case of zero vertices, which necessarily has no input
labels, needs a constant allowance. -/
noncomputable def allowance (n m : ℕ) : ℝ := if n = 0 then 1 else Time.target n m

theorem allowance_pos (hn : 0 < n) (m : ℕ) : allowance n m = Time.target n m :=
  ite_eq_right hn.ne'

def Meets (C : ℝ) (G : Instance (Fin n) (Fin m)) (z : Array Bool × ℕ) : Prop :=
  z.1.size = m ∧ G.Maximum (decode m z.1) ∧ (z.2 : ℝ) ≤ C * allowance n m

/-- Termination, exact mask, optimality and cost of the identical run.
The constant is uniform over all inputs, including multiple edges and loops. -/
def Solves (p : Solver) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
    ∃! z, p.run (encode G) = z ∧ Meets C G z

def Target := ∃ p : Solver, Solves p

theorem solves_iff (p : Solver) :
    Solves p ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
      Meets C G (p.run (encode G)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro n m G
    obtain ⟨z,⟨hz,hm⟩,_⟩ := h n m G
    exact hz.symm ▸ hm
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun n m G => ⟨_,⟨rfl,h n m G⟩,fun _ hz => hz.1.symm⟩⟩

end GMP
