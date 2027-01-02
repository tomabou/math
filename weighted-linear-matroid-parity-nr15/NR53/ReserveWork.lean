import NR53.ReserveSpread
import NR53.ProjectTotal
import NR53.ReserveCover

/-! P.23 and P.24 full registrations outside the clock list. A new column pays only for the row side and the source. Count a separate registration for a physical insertion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

section
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)} {k : ℕ}

def fanWork (m : ℕ) (A : Finset (Fin n)) :=
  ∑ i ∈ A, Reserve.count m n i.val

theorem full_price (m : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    fanWork m (univ.filter P) ≤ #((small n m).filter P)*(n+1) + #(univ.filter P)*(m+1) := by
  let Y := univ.filter P
  have v : (Y.filter fun i => i.val < m) = (small n m).filter P := by
    ext; simp [Y,and_comm]
  have a : (∑ i ∈ Y, Reserve.count m n i.val) ≤
      ∑ i ∈ Y, ((if i.val < m then n+1 else 0)+(m+1)) := by
    apply sum_le_sum
    intro i _
    unfold Reserve.count
    split <;> omega
  rw [sum_add_distrib,← sum_filter,v,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  exact a

def ratePairs (n : ℕ) (x : Cabinet F) :=
  #(freshSet (small n x.1.1.1.1.1.2) x)*(n+1) +
  #(freshSet (univ : Finset (Fin n)) x)*(x.1.1.1.1.1.2+1)

def bankPairs (n : ℕ) (x : Cabinet F) (k : ℕ) :=
  freshTotal (small n x.1.1.1.1.1.2) x k*(n+1) +
  freshTotal (univ : Finset (Fin n)) x k*(x.1.1.1.1.1.2+1)

theorem bankPairs_step (l : 0 < leftTime x) (u : 0 < leftTime (hopBack x)) :
    bankPairs n x (k+1) = ratePairs n x + bankPairs n (hopBack x) k := by
  have d : (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 := rfl
  simp only [bankPairs,freshTotal,ratePairs,l.ne',u.ne',or_self,↓reduceIte,d]
  ring

theorem Stacked.quota (d : Stacked R x P) (o : Ordered n x) (k : ℕ) :
    bankPairs n x k ≤ 38*(x.1.1.1.1.1.2+1)*(n+1) := by
  obtain ⟨a,b⟩ := d.issues o k
  exact (Nat.add_le_add (Nat.mul_le_mul_right (n+1) a)
    (Nat.mul_le_mul_right (x.1.1.1.1.1.2+1) b)).trans (by nlinarith)

end

/-! All new trial names and all new normalized permanent names at a stop cost at most three times the local quota. No assumption on the order of examining the directions is required. -/
namespace Look
variable (w : Look R x P)

include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)}

def inserts (M : Finset (Fin n)) := M.filter fun i => ¬w.fixedOld i ∧ v.fixedOld i

theorem measured_small : Measures w.dye (small n x.1.1.1.1.1.2) := by
  right;ext i;simp [dye,side]

include v
theorem inserts_le (M : Finset (Fin n)) :
    #(w.inserts v M) ≤ #(freshSet M x) := by
  rw [w.fresh_set v]
  exact card_le_card (w.inserted_sub v _)

theorem recruits_le (t : Measures w.dye M) :
    #(w.recruits M) ≤ 2 * #(freshSet M x) := by
  rw [w.fresh_set v]; exact w.recruits_bound v t

theorem inserts_work :
    fanWork x.1.1.1.1.1.2 (w.inserts v univ) ≤ ratePairs n x :=
  (full_price x.1.1.1.1.1.2 (fun i => ¬w.fixedOld i ∧ v.fixedOld i)).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (w.inserts_le v (small n x.1.1.1.1.1.2)))
      (Nat.mul_le_mul_right _ (w.inserts_le v univ)))

theorem recruits_work :
    fanWork x.1.1.1.1.1.2 (w.recruits univ) ≤ 2 * ratePairs n x := by
  unfold recruits
  refine (full_price x.1.1.1.1.1.2 (fun i => ¬w.guide.active i ∧ w.feasibleHead i)).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_right (n+1) (w.recruits_le v w.measured_small))
    (Nat.mul_le_mul_right (x.1.1.1.1.1.2+1) (w.recruits_le v (M:=univ) (.inl rfl)))).trans_eq ?_
  unfold ratePairs; ring

theorem reserve_work {A B : Finset (Fin n)} (a : A ⊆ w.recruits univ)
    (b : B ⊆ w.inserts v univ) :
    fanWork x.1.1.1.1.1.2 A + fanWork x.1.1.1.1.1.2 B ≤ 3*ratePairs n x := by
  exact (Nat.add_le_add ((sum_le_sum_of_subset a).trans (w.recruits_work v))
    ((sum_le_sum_of_subset b).trans (w.inserts_work v))).trans_eq (by ring)

end Look

end NR53.Front
