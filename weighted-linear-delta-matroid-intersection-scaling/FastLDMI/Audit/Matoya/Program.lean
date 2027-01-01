import FastLDMI.Audit.Matoya.Access

/-!
# The closed execution used at all four calls of Matoya's code

`Run` generates the returned denotation and scalar steps together.
Only the loop header refers to the public dimensions. All loop bodies
and branch arms are child programs, and the code index is never called.
The test oracle is unary. There are no rules for halving, inversion or
user-specified charges here.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

variable [Field K]

def Run (D : Dimensions) (z : K → Bool) {o : Ops K ℚ} {A B : Type} {f : A → B}
    (p : Code o f) (x : A) (r : Report K B) : Prop :=
  match p with
  | .atom a => fire z a x r
  | .reciprocal => False
  | .pair u v => ∃ a b, Run D z u x a ∧ Run D z v x b ∧ r = .pair a b
  | .seq u v => ∃ a b, Run D z u x a ∧ Run D z v a.value b ∧ r = .seq a b
  | .cond c u v => ∃ a b, Run D z c x a ∧
      (if a.value then Run D z u x b else Run D z v x b) ∧ r = .branch a b
  | .casesOpt c u v => ∃ a b, Run D z c x a ∧
      a.value.elim (Run D z u x b) (fun i => Run D z v (x,i) b) ∧ r = .casesTag a b
  | .casesSum c u v => ∃ a b, Run D z c x a ∧
      a.value.elim (fun i => Run D z u (x,i) b) (fun j => Run D z v (x,j) b) ∧
        r = .casesTag a b
  | .tab d k u => ∃ h slots t,
      HeaderStep D k h ∧ Materialized d (fun i a => Run D z u (x,i) a) h.value slots t ∧
        r = .tab h slots t
  | .scan d k s u v => ∃ a h b,
      Run D z u x a ∧ HeaderStep D k h ∧
      Fold d (fun y i t => Run D z v (x,y,i) t) h.value 0 a.value b ∧
      r = .scan h s a b

end FastLDMI.Audit.Matoya
