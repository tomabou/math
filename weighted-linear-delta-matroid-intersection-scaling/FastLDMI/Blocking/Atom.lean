import FastLDMI.MM.Code
import Mathlib.Algebra.Field.Basic

/-!
A closed scalar language for the blocking tables. The common array,
arithmetic and loop primitives have the same interpreter as the product
kernel. A front insertion is used to append two pending rank-one terms.
The `front` primitive only retrieves a single element of the enlarged
array. Its materialisation requires a separate tabulation.
-/

namespace FastLDMI.Blocking.Root
open MM

def frontTwo {G : Type} {n : ℕ} (z : G × G × (Fin n → G) × Fin (n+2)) : G :=
  Fin.cases z.1 (Fin.cases z.2.1 z.2.2.1) z.2.2.2

inductive Atom (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → Type 1 where
  | basic {A B : Type} {f : A → B} : Code K f → Atom K f
  | neqZero : Atom K (fun x : K => decide (x ≠ 0))
  | invert : Atom K (fun x : K => x⁻¹)
  | both : Atom K (fun x : Bool × Bool => x.1 && x.2)
  | disj : Atom K (fun x : Bool × Bool => x.1 || x.2)
  | neq {n} : Atom K (fun x : Fin n × Fin n => decide (x.1 ≠ x.2))
  | select {B : Type} : Atom K (fun x : Bool × B × B => if x.1 then x.2.1 else x.2.2)
  | nonempty {B : Type} : Atom K (fun t : List B => !t.isEmpty)
  | front {B : Type} {n} : Atom K (@frontTwo B n)
  | pair {A B C : Type} {f : A → B} {g : A → C} :
      Atom K f → Atom K g → Atom K (fun x => (f x,g x))
  | seq {A B C : Type} {f : A → B} {g : B → C} :
      Atom K f → Atom K g → Atom K (fun x => g (f x))
  | tab {A B : Type} {n} {f : A × Fin n → B} :
      Atom K f → Atom K (fun x i => f (x,i))
  | sum {A : Type} {n} {f : A × Fin n → K} :
      Atom K f → Atom K (fun x => total fun i => f (x,i))

namespace Atom
variable {K : Type} [Field K] [DecidableEq K] {A B : Type} {f : A → B}

/-- `front` pays two tag tests and branches, two decrements, a reference
and an element read. Even selecting an earlier slot pays the full cost.
A reference, tag or index is a single array cell. -/
def run {A B : Type} {f : A → B} (p : Atom K f) (x : A) : Result B :=
  match p with
  | .basic c => c.run x
  | .neqZero => ⟨decide (x ≠ 0),1⟩
  | .invert => ⟨if x = 0 then 0 else x⁻¹,1+1+1⟩
  | .both => ⟨x.1 && x.2,1⟩
  | .disj => ⟨x.1 || x.2,1⟩
  | .neq => ⟨decide (x.1 ≠ x.2),1⟩
  | .select => ⟨if x.1 then x.2.1 else x.2.2,1+1⟩
  | .nonempty => ⟨!x.isEmpty,1+1⟩
  | .front => ⟨frontTwo x,2+2+2+1+1⟩
  | .pair u v =>
    let a := u.run x
    let b := v.run x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := u.run x
    let b := v.run a.value
    ⟨b.value,a.cost+b.cost+1⟩
  | @tab _ _ _ _ _ n _ u =>
    let z := tabulate (Bound.given n) fun i => u.run (x,i)
    ⟨z.value,1+z.cost⟩
  | @sum _ _ _ _ n _ u =>
    let z := addUp (Bound.given n) fun i => u.run (x,i)
    ⟨z.value,1+z.cost⟩

def work {A B : Type} {f : A → B} (p : Atom K f) : ℕ :=
  match p with
  | .basic c => c.work
  | .neqZero | .both | .disj | .neq => 1
  | .invert => 3
  | .select | .nonempty => 2
  | .front => 8
  | .pair u v => u.work + v.work + 2
  | .seq u v => u.work + v.work + 1
  | @tab _ _ _ _ _ n _ u => 1 + loopCost n u.work
  | @sum _ _ _ _ n _ u => 1 + loopCost n u.work

theorem run_eq (p : Atom K f) (x : A) : p.run x = ⟨f x,p.work⟩ := by
  induction p with
  | basic c => exact c.run_eq x
  | invert =>
    simp only [run,work]
    split
    · rename_i h; rw [h,inv_zero]
    · rfl
  | pair u v iu iv => simp only [run,iu,iv,work]
  | seq u v iu iv => simp only [run,iu,iv,work]
  | tab u hu => simp only [run,hu,tabulate_uniform,work]
  | sum u hu => simp only [run,hu,addUp_uniform,work]
  | _ => rfl

end Atom
end FastLDMI.Blocking.Root
