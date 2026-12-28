import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The closed walks in the deterministic digit reduction

Each edge carries a row. A query gives a binary residual equal to
its raw value plus the two vertex potentials. Vertices need not be
distinct, and a walk records all its edge occurrences in order.
-/

namespace GMP.Queries.Digit

abbrev Bit := ZMod 2

variable {R : Type}

structure Walk (R : Type) where
  src : ℕ
  dst : ℕ
  rows : List R
  deriving DecidableEq, Repr

def score (a : R → Bit) (w : Walk R) := (w.rows.map a).sum

def edge (ends : R → ℕ × ℕ) (i : R) : Walk R := ⟨(ends i).1,(ends i).2,[i]⟩

/-- Reverse the first walk, then traverse the second. -/
def join (a b : Walk R) : Walk R := ⟨a.dst,b.dst,a.rows.reverse ++ b.rows⟩

theorem score_join (a : R → Bit) (u v : Walk R) :
    score a (join u v) = score a u + score a v := by
  simp [join,score,List.map_reverse]

@[simp] theorem score_edge (a : R → Bit) (ends : R → ℕ × ℕ) (i : R) :
    score a (edge ends i) = a i := by simp [score,edge]

def Trace (p : ℕ → Bit) (r g : R → Bit) (w : Walk R) : Prop :=
  score r w = score g w + p w.src + p w.dst

theorem Trace.combine {p : ℕ → Bit} {r g : R → Bit} {u v : Walk R}
    (a : Trace p r g u) (b : Trace p r g v) (same : u.src = v.src) :
    Trace p r g (join u v) := by
  unfold Trace
  rw [score_join,score_join,a,b,same]
  have hz := CharTwo.add_self_eq_zero (p v.src)
  simp only [join]
  calc
    _ = score g u + score g v + p u.dst + p v.dst + (p v.src + p v.src) := by ac_rfl
    _ = _ := by rw [hz,add_zero]

theorem Trace.closed {p : ℕ → Bit} {r g : R → Bit} {w : Walk R}
    (a : Trace p r g w) (close : w.src = w.dst) : score r w = score g w := by
  rw [a,close,add_assoc,CharTwo.add_self_eq_zero,add_zero]

structure Level (F j N : ℕ) (w : Walk R) : Prop where
  left : w.src < N
  right : w.dst < N
  short : w.rows.length ≤ 2^j
  prefix_eq : w.src % F^j = w.dst % F^j

def key (F j : ℕ) (w : Walk R) : ℕ × ℕ := (w.src,(w.dst / F^j) % F)

variable {F j N : ℕ} {u v : Walk R}

theorem Level.initial {ends : R → ℕ × ℕ} {i : R}
    (hi : (ends i).1 < N ∧ (ends i).2 < N) : Level F 0 N (edge ends i) :=
  ⟨hi.1,hi.2,le_rfl,by simp [Nat.mod_one]⟩

theorem Level.step (a : Level F j N u) (b : Level F j N v)
    (common : key F j u = key F j v) : Level F (j+1) N (join u v) := by
  refine ⟨a.right,b.right,?_,?_⟩
  · have h := a.short
    have k := b.short
    simp only [join,List.length_append,List.length_reverse,pow_succ]
    omega
  · have hs : u.src = v.src := congrArg Prod.fst common
    have hd : u.dst / F^j % F = v.dst / F^j % F := congrArg Prod.snd common
    simp only [join,Nat.mod_pow_succ,← a.prefix_eq,← b.prefix_eq,hs,hd]

theorem Level.closed (a : Level F j N u) (size : N ≤ F^j) : u.src = u.dst := by
  simpa only [Nat.mod_eq_of_lt (a.left.trans_le size),Nat.mod_eq_of_lt (a.right.trans_le size)]
    using a.prefix_eq

theorem score_zero (a : R → Bit) (w : Walk R) (z : ∀ i ∈ w.rows, a i = 0) :
    score a w = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact z i hi

end GMP.Queries.Digit
