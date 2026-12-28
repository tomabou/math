import GMP.Near.Tiny.Verdict

/-!
# Writing a short integer by a counted scan

The input may consist of direct scalar expressions, such as one
constant-time predecessor test for each field.
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Packing (X : Type) := X × ℕ × ℕ × ℕ

def packStep {X : Type} (p : X → ℕ) (v : X → ℕ → ℕ) (z : Packing X) :=
  (z.2.2.1+z.2.2.2*v z.1 z.2.1,z.2.2.2*p z.1)

variable {X : Type} {p n : X → ℕ} {v : X → ℕ → ℕ}

def packStepFormula (base : Formula Bit p) (get : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Formula Bit (packStep p v) := by
  let a := Formula.focus (h := fun z : Packing X => z.1) (.fst .arg) base
  let b := Formula.focus (h := fun z : Packing X => (z.1,z.2.1)) (by certify_cost) get
  exact (a.pair b).save (e := fun z =>
    (z.1.2.2.1+z.1.2.2.2*z.2.2,z.1.2.2.2*z.2.1)) (by fixed_formula)

theorem packed (p : X → ℕ) (v : X → ℕ → ℕ) (x : X) (m : ℕ) :
    sweep (fun i y => packStep p v (x,i,y)) (0,1) m =
      (encode (p x) (v x) m,p x^m) := by
  induction m with
  | zero => simp only [sweep,encode_zero,Nat.pow_zero]
  | succ m ih => rw [sweep,ih,encode_succ,Nat.pow_succ]; rfl

def Scan.word (base : Formula Bit p) (len : Formula Bit n)
    (get : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Scan n (fun x => encode (p x) (v x) (n x)) := by
  let init : Formula Bit (fun _ : X => ((0,1) : ℕ × ℕ)) := by fixed_formula
  refine ((Scan.loop len init (packStepFormula base get)).map .fst).cast ?_
  intro x
  exact congrArg Prod.fst (packed p v x (n x))

def packFormula (base : Formula Bit p) (get : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    (m : ℕ) → Formula Bit (fun x => (encode (p x) (v x) m,p x^m))
  | 0 => .pure (.pair .index .index) (.lit (.pair .index .index) (0,1))
  | m+1 => by
    let prev := packFormula base get m
    let a := Formula.focus (h := fun z : X × ℕ × ℕ =>
      (z.1,m,z.2)) (by certify_cost) (packStepFormula base get)
    exact prev.save a

def wordFormula (base : Formula Bit p) (get : Formula Bit (fun z : X × ℕ => v z.1 z.2)) (m : ℕ) :
    Formula Bit (fun x => encode (p x) (v x) m) :=
  (packFormula base get m).left .index

end GMP.Near.Micro
