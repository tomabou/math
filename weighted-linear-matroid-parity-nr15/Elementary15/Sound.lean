import Elementary15.Rules

/-!
# Soundness of the elementary execution rules

The induction follows the execution derivation, including the derivations
of each recursive child, each suspended entry and the final projection.
The auxiliary induction in the internal-node case identifies the running
state and cost at every prefix of the list of children.
-/
set_option autoImplicit false
namespace NR15.Elementary
open NR53

variable {F X Y : Type} [Field F] [DecidableEq F]

/-- An elementary derivation determines both components of the metered execution. -/
theorem Exec.sound {p : Code F X Y} {q t : ℕ} {x : X} {y : Y}
    (h : Exec p q x y t) : p.metered q x = (y,t) := by
  induction h with
  | seq _ _ a b | pair _ _ a b | yes _ _ a b | no _ _ a b =>
      simp [Code.metered, a, b]
  | divZero _ _ e | divideField _ _ e | quotZero _ _ e | quotient _ _ e
  | remZero _ _ e | remainder _ _ e => simp [Code.metered, e]
  | loopStep _ _ a b =>
      simp only [Code.metered] at a ⊢
      rw [iterations]
      simp only [a,b]
  | halveStop _ _ h =>
      simp only [Code.metered]
      rw [halvings, ite_eq_right h]
  | halveNext h _ _ a b =>
      simp only [Code.metered] at b ⊢
      rw [halvings, ite_eq_left h]
      simp only [a,b]
  | leaf _ a =>
      simp only [Code.metered,descend,a]
  | @node X Y S p start child join finish q d n t u x y
      s total arg res a b c _ init _ _ _ sum _ first get recRun put last =>
      let inner := fun z =>
        let m := child.metered q z
        let r := descend (p.metered q) (start.metered q) (child.metered q)
          (join.metered q) (finish.metered q) d m.1
        let v := join.metered q (z,r.1)
        (v.1,m.2 + r.2 + v.2)
      have prefix_eq : ∀ i, i ≤ n →
          iterations inner (x,d) (s 0) i = (s i,total i) := by
        intro i hi
        induction i with
        | zero => simp only [iterations,init]
        | succ i ih =>
          have lt : i < n := hi
          have run := recRun i lt
          simp only [Code.metered] at run
          rw [iterations]
          simp only [ih lt.le, inner, get i lt, run, put i lt, sum i lt]
      simp only [Code.metered, descend, first]
      rw [prefix_eq n le_rfl]
      simp only [last]
  | @scope X Y reader boundary body q w n k t u x y z cells cost
      slot _ _ _ _ entry inner proj =>
      subst k
      have tab : Scope.sheets reader w x = cells := by
        funext i j l
        exact (reader.metered_entry (x,i,j,l) w q).1.symm.trans
          (congrArg Prod.fst (entry i j l))
      rw [ReadAudit.project_exact] at proj
      simp only [Code.metered,Scope.invoke,tab,inner]
      exact congrArg (fun v : Y × ℕ => (v.1,t + v.2)) proj
  | _ => rfl

#print axioms Exec.sound

end NR15.Elementary
