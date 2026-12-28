import GMP.Cluster.Pair

/-!
# Endpoint parity in paired form

The rays from a common anchor cancel in pairs. An empty output
slot has two zero endpoints and evaluates to the empty path.
-/

namespace GMP.Cluster

open GMP.Queries.Digit

def occupied (x : ℕ) := flag (x ≠ 0)

def ray (s : Store) (e x : ℕ) := if x = 0 then (0 : Bit) else crossing s e x 1

def onPair (s : Store) (e : ℕ) (p : ℕ × ℕ) := crossing s e p.1 p.2

theorem occupied_zero : occupied 0 = 0 := by simp [occupied,flag]

theorem ray_zero (s : Store) (e : ℕ) : ray s e 0 = 0 := ite_eq_left rfl

theorem crossing_same (s : Store) (e x : ℕ) : crossing s e x x = 0 := by
  simp [crossing,flag,(path_spec _ _ _ _).1]

theorem crossing_chain (s : Store) (e x y : ℕ) :
    crossing s e x 1 + crossing s e y 1 = crossing s e x y := by
  by_cases a : inside (cut s e) x <;> by_cases b : inside (cut s e) y <;>
    by_cases c : inside (cut s e) 1 <;>
    simp [crossing,flag,(path_spec _ _ _ _).1,a,b,c,CharTwo.add_self_eq_zero]

namespace Tuple

variable {k : ℕ} {p : Pairs k} {ok : ℕ → Prop}

theorem zero_sum (h : ∀ a ∈ list k p, joined ok a) :
    sum (fun a => occupied a.1 + occupied a.2) k p = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [list,List.forall_mem_cons] at h
    rw [sum,ih h.2,add_zero]
    rcases h.1 with zero|⟨a,b,_⟩
    · simp [zero,occupied_zero]
    simp [occupied,flag,a,b,CharTwo.add_self_eq_zero]

theorem rays_sum (h : ∀ a ∈ list k p, joined ok a) (s : Store) (e : ℕ) :
    sum (fun a => ray s e a.1 + ray s e a.2) k p = sum (onPair s e) k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [list,List.forall_mem_cons] at h
    rw [sum,sum,ih h.2]
    congr 1
    rcases h.1 with zero|⟨a,b,_⟩
    · simp [zero,ray_zero,onPair,crossing_same]
    simp [ray,a,b,crossing_chain,onPair]

end Tuple
end GMP.Cluster
