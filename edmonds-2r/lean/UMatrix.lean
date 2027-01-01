import ULoop

/-!
# Uniform dense arithmetic

All matrices contain addresses. A product constructs every entry by an
inner loop of individual multiplications and a loop of scalar additions.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

variable {I J K L F : Type}

namespace Job

def sumForwardAux [Ix I] (x : I → Slot) :
    (k i : ℕ) → i + k ≤ Ix.size I → Slot → Job Slot
  | 0, _, _, z => pure z
  | k+1, i, h, z => do
    let _ ← visit
    let w ← add z (x (Ix.equiv.symm ⟨i, by omega⟩))
    sumForwardAux x k (i+1) (by omega) w

def sumAux [Ix I] (x : I → Slot) (k : ℕ) (h : k ≤ Ix.size I) : Job Slot :=
  sumForwardAux x k 0 (by omega) 0

def sum [Ix I] (x : I → Slot) := sumAux x _ le_rfl

def dot [Ix I] (x y : I → Slot) : Job Slot := do
  let z ← tab (fun i => mul (x i) (y i))
  sum z

def mm [Ix J] [Ix K] [Ix L] (x : Matrix J K Slot) (y : Matrix K L Slot) :
    Job (Matrix J L Slot) :=
  matrix fun i j => dot (fun k => x i k) (fun k => y k j)

def mv [Ix J] [Ix K] (x : Matrix J K Slot) (y : K → Slot) : Job (J → Slot) :=
  tab fun i => dot (fun k => x i k) y

def vm [Ix J] [Ix K] (x : J → Slot) (y : Matrix J K Slot) : Job (K → Slot) :=
  tab fun i => dot x (fun j => y j i)

def vadd [Ix I] (x y : I → Slot) : Job (I → Slot) :=
  tab fun i => add (x i) (y i)

def vscale [Ix I] (x : Slot) (y : I → Slot) : Job (I → Slot) :=
  tab fun i => mul x (y i)

end Job

namespace Checks
variable [Field F] [DecidableEq F] [Height F] {s : Tape F} {b b' : ℕ}
variable [Ix I] {x y : I → Slot} {v w : I → F}

theorem sumForwardAux (a : s.Vec x v b) (n : ℕ) (hn : n ≤ Ix.size I)
    (k i : ℕ) (h : i+k = n) {z : Slot}
    (acc : s.Val z (∑ j : Fin i, v (Ix.equiv.symm ⟨j.val, by omega⟩)) (1+i*(b+1))) :
    Checks s (Job.sumForwardAux x k i (by omega) z) (k*24+2) (1 + n*(b+1))
      (fun t u => t.Val u (∑ j : Fin n, v (Ix.equiv.symm
        ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)) (1+n*(b+1))) := by
  induction k generalizing s i z with
  | zero =>
    rw [Job.sumForwardAux]
    simp only [Nat.add_zero] at h
    subst i
    exact .done acc
  | succ k ih =>
    rw [Job.sumForwardAux, Nat.succ_mul]
    refine (visit s _).bind' (d := 6 + (k*24+2)) (by omega) le_rfl ?_
    intro t st _ _
    refine (add (acc.use st) ((a _).use st)).bind' (d := k*24+2) le_rfl ?_ ?_
    · have : (i+1)*(b+1) ≤ n*(b+1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    intro u tu prev hp
    refine ih (a.use (st.trans tu)) (i+1) (by omega) ?_
    rw [Fin.sum_univ_castSucc]
    exact hp.mono (by rw [Nat.succ_mul]; omega)

theorem sumAux (a : s.Vec x v b) (k : ℕ) (h : k ≤ Ix.size I) :
    Checks s (Job.sumAux x k h) (k*24+2) (1 + k*(b+1))
      (fun t z => t.Val z (∑ i : Fin k, v (Ix.equiv.symm
        ⟨i.val,lt_of_lt_of_le i.isLt h⟩)) (1 + k*(b+1))) := by
  unfold Job.sumAux
  refine sumForwardAux a k h k 0 (Nat.zero_add _) ?_
  simpa using s.zero

variable [Fintype I]

theorem sum (a : s.Vec x v b) :
    Checks s (Job.sum x) (card I*24+2) (1+card I*(b+1))
      (fun t z => t.Val z (∑ i, v i) (1+card I*(b+1))) := by
  unfold Job.sum
  rw [← Ix.size_eq I]
  refine (sumAux a _ le_rfl).map ?_
  intro t _ z val
  exact val.congr ((Ix.equiv (I := I)).symm.sum_comp v)

theorem dot (a : s.Vec x v b) (a' : s.Vec y w b') :
    Checks s (Job.dot x y) (card I*48+4) (1+card I*(b+b'+2))
      (fun t z => t.Val z (∑ i, v i * w i) (1+card I*(b+b'+2))) := by
  unfold Job.dot
  refine (vec (s := s) (c := 6) (H := 1+card I*(b+b'+2))
    (v := fun i => v i * w i) (b := b+b'+1) ?_).bind' (d := card I*24+2)
    (by omega) le_rfl ?_
  · intro i t st
    have ci := Fintype.card_pos_iff.mpr (Nonempty.intro i)
    have h := Nat.le_mul_of_pos_left (b+b'+2) ci
    exact (mul ((a i).use st) ((a' i).use st)).mono le_rfl (by omega)
  · exact fun _ _ _ terms => sum terms

theorem vadd (a : s.Vec x v b) (a' : s.Vec y w b') :
    Checks s (Job.vadd x y) (card I*18+2) (b+b'+1)
      (fun t z => t.Vec z (v+w) (b+b'+1)) :=
  vec (c := 6) fun i _ st => add ((a i).use st) ((a' i).use st)

theorem vscale {k : Slot} {c : F} (a : s.Val k c b) (a' : s.Vec y w b') :
    Checks s (Job.vscale k y) (card I*18+2) (b+b'+1)
      (fun t z => t.Vec z (c • w) (b+b'+1)) :=
  vec (c := 6) fun i _ st => mul (a.use st) ((a' i).use st)

variable [Ix J] [Ix K] [Ix L] [Fintype J] [Fintype K] [Fintype L]

theorem mm {A : Matrix J K Slot} {B : Matrix K L Slot} {M : Matrix J K F} {N : Matrix K L F}
    (a : s.Mat A M b) (a' : s.Mat B N b') :
    Checks s (Job.mm A B) (card J * card L * (card K * 48 + 16) + 2)
      (1 + card K * (b+b'+2)) (fun t z => t.Mat z (M*N) (1 + card K * (b+b'+2))) := by
  unfold Job.mm
  refine mat (c := card K*48+4) ?_
  intro i j _ st
  exact dot (v := fun k => M i k) (w := fun k => N k j)
    (fun k => (a i k).use st) (fun k => (a' k j).use st)

theorem mv {A : Matrix J K Slot} {y : K → Slot} {M : Matrix J K F} {w : K → F}
    (a : s.Mat A M b) (a' : s.Vec y w b') :
    Checks s (Job.mv A y) (card J * (card K * 48 + 16) + 2)
      (1 + card K * (b+b'+2))
      (fun t z => t.Vec z (M.mulVec w) (1 + card K * (b+b'+2))) := by
  unfold Job.mv
  refine vec (c := card K*48+4) ?_
  intro i _ st
  exact dot (v := fun k => M i k) (fun k => (a i k).use st) (a'.use st)

theorem vm {x : J → Slot} {A : Matrix J K Slot} {v : J → F} {M : Matrix J K F}
    (a : s.Vec x v b) (a' : s.Mat A M b') :
    Checks s (Job.vm x A) (card K * (card J * 48 + 16) + 2)
      (1 + card J * (b+b'+2))
      (fun t z => t.Vec z (Matrix.vecMul v M) (1 + card J * (b+b'+2))) := by
  unfold Job.vm
  refine vec (c := card J*48+4) ?_
  intro i _ st
  exact dot (w := fun j => M j i) (a.use st) (fun j => (a' j i).use st)

end Checks
end SymbolicRank.Uniform
