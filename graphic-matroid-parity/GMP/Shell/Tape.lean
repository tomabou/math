import GMP.Shell.Position
import GMP.Goal

/-!
# Projection tapes for frozen searches

A tape is an array of triples of references. Zero is the empty path
projection, one through `m` are the original pair labels, and a gate
at zero-based index `j` receives name `m+1+j`. Its three input names
must be strictly smaller. Repetitions are permitted and cancel.
-/

namespace GMP.Shell

open scoped symmDiff

abbrev Gate := ℕ × ℕ × ℕ

abbrev Seed := ℕ × ℕ

namespace Tape

variable {m : ℕ}

def gate (g : Array Gate) (j : ℕ) : Gate := g[j]?.getD (0,0,0)

def seed (s : Array Seed) (j : ℕ) : Seed := s[j]?.getD (0,0)

def earlier (r : ℕ) (x : Gate) : Prop := x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r

def combine (V : ℕ → Finset (Fin m)) (x : Gate) :=
  (V x.1 ∆ V x.2.1) ∆ V x.2.2

structure Valid (g : Array Gate) (V : ℕ → Finset (Fin m)) : Prop where
  empty : V 0 = ∅
  label : ∀ p : Fin m, V (p.val+1) = {p}
  acyclic : ∀ j < g.size, earlier (m+1+j) (gate g j)
  value : ∀ j < g.size, V (m+1+j) = combine V (gate g j)

def Ready (m : ℕ) (g : Array Gate) (s : Array Seed) : Prop :=
  ∀ j < s.size, (seed s j).1 < m+1+g.size ∧ (seed s j).2 < m+1+g.size

def effects (V : ℕ → Finset (Fin m)) (s : Array Seed) : ℕ → Finset (Fin m)
  | 0 => ∅
  | i+1 => (effects V s i ∆ V (seed s i).1) ∆ V (seed s i).2

def result (V : ℕ → Finset (Fin m)) (s : Array Seed) (J : Finset (Fin m)) :=
  J ∆ effects V s s.size

end Tape

end GMP.Shell
