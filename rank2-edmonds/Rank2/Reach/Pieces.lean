import Rank2.Reach.Plan

/-! Breaking a transfer into line classes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

variable {P : Plan m} {l : Fin m}

def part (A : Matrix I T K) (D : Matrix T J K) (s : Support m) (x y : Fin m → K) :=
  A * mask s K * (scales y - scales x) * D

theorem part_apply (A : Matrix I T K) (D : Matrix T J K) (s : Support m)
    (x y : Fin m → K) (p : I) (q : J) :
    part A D s x y p q =
      ∑ r : T, if s r.1 then A p r * (y r.1 - x r.1) * D r q else 0 := by
  rw [part,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sub,Matrix.sub_apply]
  cases e : s r.1 <;> simp [scales,mask,Matrix.mul_diagonal,e,mul_sub]

theorem part_all (A : Matrix I T K) (D : Matrix T J K) (x y : Fin m → K) :
    part A D (allY m) x y = A * (scales y - scales x) * D := by
  have h : mask (allY m) K = 1 := by simp [mask,allY]
  rw [part,h,Matrix.mul_one]

theorem part_zero (h : ∀ i, s i = true → x i = y i) : part A D s x y = 0 := by
  ext p q
  rw [part_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  cases e : s r.1
  · simp
  · simp [h r.1 e]

theorem part_congr {z : Fin m → K} (h : ∀ i, s i = true → x i = z i) :
    part A D s x y = part A D s z y := by
  ext p q
  rw [part_apply,part_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases e : s r.1
  · simp
  · simp [h r.1 e]

theorem part_line {v : I → K} (h : ∀ i, s i = true → ∀ u, Parallel v (A.col (i,u)))
    (D : Matrix T J K) (x y : Fin m → K) (q : J) : Parallel v ((part A D s x y).col q) := by
  let term (r : T) := if s r.1 then ((y r.1 - x r.1) * D r q) • A.col r else 0
  have he : (part A D s x y).col q = ∑ r : T, term r := by
    funext p
    rw [Matrix.col_apply,part_apply,Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases e : s r.1
    · simp [term,e]
    · simp [term,e,smul_eq_mul]; ring
  rw [he]
  apply Parallel.sum
  intro r
  unfold term
  split
  · rename_i e
    exact (h _ e _).smul _
  · exact Parallel.zero _

theorem part_inactive (hp : Pattern P A D) (s : Support m) (x y : Fin m → K)
    (f : Fin m → Bool)
    (hf : ∀ i, P.active i = true → s i = f (P.label i)) :
    part A D s x y = ∑ l, if f l then part A D (P.slice l) x y else 0 := by
  ext p q
  rw [part_apply,Matrix.sum_apply]
  simp only [Matrix.ite_apply,part_apply,Matrix.zero_apply,Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (P.label r.1)]
  · cases e : P.active r.1
    · rcases hp.inactive _ e with hh|hh
      · have ht : A p r = 0 := congrFun (hh r.2) p
        simp [ht]
      · have ht : D r q = 0 := hh r.2 q
        simp [ht]
    · simp [Plan.slice,e,hf r.1 e]
  · intro l _ hl
    simp [Plan.slice,Ne.symm hl]
  · simp

theorem part_sum (hp : Pattern P A D) (x y : Fin m → K) :
    (∑ l, part A D (P.slice l) x y) = A * (scales y - scales x) * D := by
  rw [← part_all,part_inactive hp _ _ _ (fun _ => true) (by intros; rfl)]
  simp

end Rank2.Reach
