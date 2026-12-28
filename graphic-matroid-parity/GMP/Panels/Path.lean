import GMP.Panels.Quad

/-!
# An ordered pivot at each level

The path is indexed from the source level upward. This is also
the index order used by the scalar comparison stack.
-/

namespace GMP.Panels.Board

open UMP.Root UMP.Root.UnitStep UMP.Profile

variable {R : Type} {B : Board R} {x y e f i j a b : R} {h d : ℕ}

structure Path (B : Board R) (h : ℕ) where
  pair : ℕ → R × R
  source : B.level (pair 0).1 = 0 ∧ B.level (pair 0).2 = 0 ∧
    B.source (pair 0).1 = true ∧ B.source (pair 0).2 = true ∧ (pair 0).1 ≠ (pair 0).2
  minor : ∀ d, d < h → Cross (B.A (pair (d+1)).1) (B.A (pair (d+1)).2)
    (pair d).1 (pair d).2

namespace Path

variable (p : B.Path h)

def pivot (d : ℕ) (bound : d < h) : Pivot R Bit :=
  ⟨(p.pair d).1,(p.pair d).2,B.A (p.pair (d+1)).1,B.A (p.pair (d+1)).2,p.minor d bound⟩

theorem level (d : ℕ) (bound : d ≤ h) :
    B.level (p.pair d).1 = d ∧ B.level (p.pair d).2 = d := by
  induction d with
  | zero => exact ⟨p.source.1,p.source.2.1⟩
  | succ d ih =>
    have old := ih (Nat.le_of_succ_le bound)
    have eq := old.1.trans old.2.symm
    have c := p.minor d bound
    exact ⟨(column_level eq c).trans (by rw [old.1]),
      (column_level eq (Cross.swap_columns c)).trans (by rw [old.1])⟩

theorem possible (d : ℕ) (bound : d ≤ h) : B.Possible (p.pair d).1 (p.pair d).2 := by
  induction d with
  | zero => exact ⟨_,.leaf p.source.1 p.source.2.1 p.source.2.2.1
      p.source.2.2.2.1 p.source.2.2.2.2⟩
  | succ d ih => exact (ih (Nat.le_of_succ_le bound)).up (p.minor d bound)

def trace (d : ℕ) := (List.range d).reverse.map p.pair

theorem trace_succ (d : ℕ) : p.trace (d+1) = p.pair d :: p.trace d := by
  simp [trace,List.range_succ]

theorem route (d : ℕ) (bound : d ≤ h) :
    B.Route (p.pair d).1 (p.pair d).2 (p.trace d) := by
  induction d with
  | zero => exact .leaf p.source.1 p.source.2.1 p.source.2.2.1 p.source.2.2.2.1 p.source.2.2.2.2
  | succ d ih =>
    rw [p.trace_succ]
    exact .up (p.minor d bound) (ih (Nat.le_of_succ_le bound))

theorem trace_length (d : ℕ) : (p.trace d).length = d := by simp [trace]

def extend (g : Cross (B.A i) (B.A j) (p.pair h).1 (p.pair h).2) : B.Path (h+1) where
  pair d := if d = h+1 then (i,j) else p.pair d
  source := by simpa using p.source
  minor := by
    intro d bound
    by_cases last : d = h
    · subst d
      simpa using g
    have notLast : d+1 ≠ h+1 := by omega
    have small : d ≠ h+1 := by omega
    simpa only [notLast,small,ite_false] using p.minor d (by omega)

theorem extend_top (g : Cross (B.A i) (B.A j) (p.pair h).1 (p.pair h).2) :
    (p.extend g).pair (h+1) = (i,j) := by simp [extend]

theorem extend_trace (g : Cross (B.A i) (B.A j) (p.pair h).1 (p.pair h).2) :
    (p.extend g).trace (h+1) = p.pair h :: p.trace h := by
  rw [trace_succ]
  have same (d : ℕ) (bound : d ≤ h) : (p.extend g).pair d = p.pair d :=
    ite_eq_right (show d ≠ h+1 by omega)
  rw [same _ le_rfl]
  exact congrArg _ (List.map_congr_left (fun d hd =>
    same d (Nat.le_of_lt (List.mem_range.mp (List.mem_reverse.mp hd)))))

end Path

theorem Route.path {xs : List (R × R)} (r : B.Route i j xs) :
    ∃ p : B.Path xs.length, p.pair xs.length = (i,j) ∧ p.trace xs.length = xs := by
  induction r with
  | @leaf i j l r a b diff =>
    exact ⟨⟨fun _ => (i,j),⟨l,r,a,b,diff⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl,rfl⟩
  | @up i j a b xs c _ ih =>
    obtain ⟨p,e,t⟩ := ih
    have g' : Cross (B.A i) (B.A j) (p.pair xs.length).1 (p.pair xs.length).2 := by rw [e]; exact c
    exact ⟨p.extend g',p.extend_top g',(p.extend_trace g').trans (by rw [e,t])⟩

end GMP.Panels.Board
