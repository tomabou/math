import GMP.Panels.Examine

/-!
# The ambiguous sum of two single cuts

A false sum hit of type (0,0) identifies one of the single cuts by
the auxiliary crossing bit. A false hit of type (1,1) instead needs
a second row of a different known color, incident with both cuts.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch UMP.Root

variable {n : ℕ} {B : Board (Fin n)}

structure Twin (L : Guide B) (u : Front (Fin n)) (p : Issue → Prop) (i j a : Fin n) :
    Prop where
  ordinary : L.ordinary a
  pending : p (issue (keys B i j) a.val 2)
  repair : ∀ b, u.Request a b → B.A i b ≠ 0 → B.A j b ≠ 0 →
    B.Possible a b → L.justified (issue (keys B i j) a.val 2)

def SumTest (L : Guide B) (u : Front (Fin n)) (p : Issue → Prop) (i j : Fin n)
    (z : Crossing) : Prop :=
  (z.1.1 = false ∧ u.Agree (B.A i) (B.A j)) ∨
  ∃ a, z.1 = (lookup B u i j).report a ∧ u.keep a = true ∧
    (B.A i a = 0 → B.A j a = 0 → Obstacle L u p i j a (if z.2.1 then 0 else 1)) ∧
    (B.A i a ≠ 0 → B.A j a ≠ 0 → Twin L u p i j a)

def resolveRow (k : Keys) (b : Reply) (z : Crossing) : Run Alert :=
  branch (isZero z.1.2.2.2.1)
    (fun _ =>
      branch (isZero z.1.2.2.2.2)
        (fun _ =>
          branch (ret z.2.1)
            (fun _ => ret (live k 0 z.1))
            (fun _ => ret (live k 1 z.1)))
        (fun _ => ret (lower z.1 b)))
    (fun _ =>
      branch (isZero z.1.2.2.2.2)
        (fun _ => ret (lower z.1 b))
        (fun _ => ret (apart k 2 z.1 b)))

def resolve (k : Keys) (a b : Reply) (z : Crossing) : Run Alert :=
  branch (ret z.1.1)
    (fun _ => branch (Cost.eq z.1.2.2.1 a.2.2.1)
      (fun _ => resolveRow k b z)
      (fun _ => resolveRow k a z))
    (fun _ => ret agree)

def determine (k : Keys) (a b : Reply) (z : Crossing) : Run Alert :=
  branch (dependent a b) (fun _ => resolve k a b z) (fun _ => ret (lower a b))

theorem resolveRow_cost (k : Keys) (b : Reply) (z : Crossing) :
    (resolveRow k b z).2 ≤ 5 := by
  by_cases c : z.1.2.2.2.1 = 0 <;> by_cases d : z.1.2.2.2.2 = 0 <;>
    cases f : z.2.1 <;> simp [resolveRow,branch,isZero,ret,c,d,f]

theorem resolve_cost (k : Keys) (a b : Reply) (z : Crossing) : (resolve k a b z).2 ≤ 8 := by
  have l := resolveRow_cost k a z
  have r := resolveRow_cost k b z
  cases h : z.1.1 <;> by_cases same : z.1.2.2.1 = a.2.2.1 <;>
    simp [resolve,branch,Cost.eq,ret,h,same] <;> omega

theorem determine_cost (k : Keys) (a b : Reply) (z : Crossing) :
    (determine k a b z).2 ≤ 16 := by
  have cap := resolve_cost k a b z
  by_cases t : (dependent a b).1 = true <;>
    simp only [determine,branch,t,Bool.false_eq_true,ite_false,ite_true,ret,dependent_cost] <;>
    omega

end GMP.Panels.Short
