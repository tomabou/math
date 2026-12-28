import GMP.Panels.SumSpec

/-!
# Selecting a valid pair from two single cuts

Four individual searches suffice to choose two eligible rows of
different colors, unless an immediate certificate or an auxiliary
repair request has been found. Only a tied pair requires the sum
response in the final decision.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch UMP.Root

def choosePair (k : Keys) (c d a b : Reply) (z : Crossing) : Run Alert :=
  branch (ret c.1) (fun _ =>
    branch (ret d.1) (fun _ =>
      branch (Cost.eq c.2.2.1 d.2.2.1)
        (fun _ =>
          branch (ret a.1) (fun _ => determine k a d z) (fun _ =>
            branch (ret b.1) (fun _ => determine k c b z) (fun _ => ret support)))
        (fun _ => determine k c d z))
      (fun _ => ret eraseR))
    (fun _ => ret eraseL)

def diagnose (k : Keys) (c d a b : Reply) (z : Crossing) : Run Alert :=
  examineL k c fun _ =>
  examineR k d fun _ =>
  examineL k a fun _ =>
  examineR k b fun _ =>
  choosePair k c d a b z

theorem choosePair_cost (k : Keys) (c d a b : Reply) (z : Crossing) :
    (choosePair k c d a b z).2 ≤ 22 := by
  have h₁ := determine_cost k a d z
  have h₂ := determine_cost k c b z
  have h₃ := determine_cost k c d z
  cases hc : c.1 <;> cases hd : d.1 <;> by_cases same : c.2.2.1 = d.2.2.1 <;>
    cases ha : a.1 <;> cases hb : b.1 <;>
    simp only [choosePair,branch,ret,Cost.eq,hc,hd,ha,hb,same,decide_true,decide_false,
      Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem diagnose_cost (k : Keys) (c d a b : Reply) (z : Crossing) :
    (diagnose k c d a b z).2 ≤ 34 := by
  unfold diagnose
  apply (examineL_cost _ _ _).trans
  apply Nat.add_le_add_right
  apply (examineR_cost _ _ _).trans
  apply Nat.add_le_add_right
  apply (examineL_cost _ _ _).trans
  apply Nat.add_le_add_right
  apply (examineR_cost _ _ _).trans
  exact Nat.add_le_add_right (choosePair_cost _ _ _ _ _ _) _

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j a b : Fin n} {p : Issue → Prop} {z : Crossing}

theorem SumTest.determine (h : SumTest L u p i j z)
    (acc : B.Accurate u) (top : u.Request i j) (req : u.Request a b)
    (ordinary : ∀ b, B.A i b ≠ 0 → L.ordinary b)
    (na : B.A i a ≠ 0) (mb : B.A j b ≠ 0) :
    Safe L u p i j (Short.determine (keys B i j)
      ((lookup B u i j).report a) ((lookup B u i j).report b) z).1 := by
  let l := lookup B u i j
  have eq : (dependent (l.report a) (l.report b)).1 = true ↔
      B.A i a * B.A j b = B.A i b * B.A j a := by
    simp [dependent,l,lookup,Lookup.report,isZero,fsub,fmul,sub_eq_zero]
  change Safe L u p i j (Short.determine (keys B i j) (l.report a) (l.report b) z).1
  unfold Short.determine branch
  by_cases dep : (dependent (l.report a) (l.report b)).1 = true
  · rw [ite_eq_left dep]
    have nz := mul_ne_zero na mb
    rw [eq.mp dep] at nz
    exact h.resolve acc top req ordinary na (right_ne_zero_of_mul nz)
      (left_ne_zero_of_mul nz) mb
  · rw [ite_eq_right dep]
    exact .descend req (fun bad => dep (eq.mpr bad))

end GMP.Panels.Short
