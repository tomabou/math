import GMP.Greedy.Components

/-!
# Input chart for graphic parity search

Positions have one-based identifiers. The interval of a selected edge
is on the side away from its component's largest vertex. A root interval
is the entire component. Every unselected input edge carries the two
preorder ranks of its endpoints. Zero and the auxiliary range are unused
at initialization.
-/

namespace GMP.Tree

open GMP.Greedy UMP

abbrev Row := Bool × ℕ × ℕ

def blank : Row := (false,0,0)

def row (a : Array Row) (i : ℕ) := a[i]?.getD blank

def capacity (n m : ℕ) := 6*m+3*n+3

variable {n m : ℕ}

def inputId (e : Fin m × Bool) := 2*e.1.val + e.2.toNat + 1

def rootId (m : ℕ) (v : Fin n) := 2*m+v.val+1

def inside (I : ℕ × ℕ) (i : ℕ) := I.1 ≤ i ∧ i < I.2

def crosses (I : ℕ × ℕ) (i j : ℕ) := ¬ (inside I i ↔ inside I j)

def interval (I : ℕ × ℕ) (n : ℕ) := I.1 < I.2 ∧ I.2 ≤ n

structure Chart (G : Instance (Fin n) (Fin m)) (s : Selection m) (a : Array Row) where
  c : Greedy.Color n
  components : Greedy.Components G (Instance.positions s) c
  fixed : ∀ x, c (c x) = c x
  maximal : ∀ x, x ≤ c x
  rank : Fin n ≃ Fin n
  cut : Fin m × Bool → ℕ × ℕ
  roots : Fin n → ℕ × ℕ
  size : a.size = capacity n m
  null : row a 0 = blank
  aux : ∀ i, 2*m+n < i → row a i = blank
  selected : ∀ e ∈ Instance.positions s, row a (inputId e) = (true,cut e)
  other : ∀ e ∉ Instance.positions s, row a (inputId e) =
    (false,(rank (G.edge e).1).val,(rank (G.edge e).2).val)
  root : ∀ v, c v = v → row a (rootId m v) = (true,roots v)
  inactive : ∀ v, c v ≠ v → row a (rootId m v) = blank
  cut_bound : ∀ e ∈ Instance.positions s, interval (cut e) n
  root_bound : ∀ v, c v = v → interval (roots v) n
  root_mem : ∀ v, c v = v → ∀ x, inside (roots v) (rank x).val ↔ c x = v
  excludes : ∀ e ∈ Instance.positions s, ∀ v, c v = v → ¬ inside (cut e) (rank v).val
  edge_cross : ∀ e ∈ Instance.positions s, ∀ f ∈ Instance.positions s,
    crosses (cut e) (rank (G.edge f).1).val (rank (G.edge f).2).val ↔ e = f

theorem inputId_bounds (e : Fin m × Bool) : 1 ≤ inputId e ∧ inputId e ≤ 2*m := by
  rcases e with ⟨p,b⟩
  cases b <;> simp [inputId]
  omega

theorem inputId_injective : Function.Injective (@inputId m) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  cases b <;> cases c <;> simp [inputId,Fin.ext_iff] at * <;> omega

theorem rootId_bounds (m : ℕ) (v : Fin n) : 2*m < rootId m v ∧ rootId m v ≤ 2*m+n := by
  unfold rootId
  omega

end GMP.Tree
