import FastLDMI.MM.Restrict
import FastLDMI.MM.Basis

/-!
A closed extension of the product language for elimination. A product node
executes the entire `Seed.run` algorithm, including the cost of preparing
the coefficients and sizes. The natural sum is a loop with one addition
per scalar, used to count marked indices. No operation accepts either a
cost or an arbitrary function to evaluate.
-/

namespace FastLDMI.MM.Schur
open Matrix

def Good (s : Seed) : Prop :=
  ∀ {F : Type} [Field F] {L m n k : ℕ}, 0 < L → m ≤ L → n ≤ L → k ≤ L →
    ∀ (A : Rect F m k) (B : Rect F k n),
      Matrix.of (s.run L A B).value = A * B

/-- Recover a tag and offset by testing the midpoint. -/
def splitHalf {n : ℕ} (i : Fin (n+n)) : Bool × Fin n :=
  if h : i.val < n then (false, ⟨i.val,h⟩)
  else (true, ⟨i.val - n, by omega⟩)

@[simp] theorem splitHalf_atHalf {n : ℕ} (p : Bool) (i : Fin n) :
    splitHalf (atHalf p i) = (p,i) := by
  apply Prod.ext
  · cases p <;> simp [splitHalf,atHalf,i.isLt]
  · apply Fin.ext
    cases p <;> simp [splitHalf,atHalf,i.isLt]

inductive Op (F : Type) [Field F] [DecidableEq F] :
    {A B : Type} → (A → B) → Type 1 where
  | basic {A B : Type} {f : A → B} (p : Code F f) : Op F f
  | invert : Op F (fun x : F => x⁻¹)
  | nonzero : Op F (fun x : F => decide (x ≠ 0))
  | bit : Op F (fun x : Bool => if x then 1 else (0 : ℕ))
  | both : Op F (fun x : Bool × Bool => x.1 && x.2)
  | tag (p : Bool) : Op F (fun x : Bool => decide (p = x))
  | same {n : ℕ} : Op F (fun x : Fin n × Fin n => decide (x.1 = x.2))
  | equal : Op F (fun x : ℕ × ℕ => decide (x.1 = x.2))
  | length {n : ℕ} : Op F (@Bound.length n)
  | pick : Op F (fun x : Bool × F × F => if x.1 then x.2.1 else x.2.2)
  | embed {n : ℕ} (p : Bool) : Op F (@atHalf n p)
  | separate {n : ℕ} : Op F (@splitHalf n)
  | pair {A B C : Type} {f : A → B} {g : A → C} :
      Op F f → Op F g → Op F (fun x => (f x,g x))
  | seq {A B C : Type} {f : A → B} {g : B → C} :
      Op F f → Op F g → Op F (fun x => g (f x))
  | tab {A B : Type} {n : ℕ} {f : A × Fin n → B} :
      Op F f → Op F (fun x i => f (x,i))
  | sum {A : Type} {n : ℕ} {f : A × Fin n → ℕ} :
      Op F f → Op F (fun x => total fun i => f (x,i))
  | product {L m n k : ℕ} (hl : 0 < L) (hm : m ≤ L) (hn : n ≤ L) (hk : k ≤ L) :
      Op F (fun x : Rect F m k × Rect F k n => x.1 * x.2)

namespace Op
variable {F : Type} [Field F] [DecidableEq F]

/-- `invert` tests for zero before dividing. Both branches use one operation.
The midpoint split charges for the comparison and branch, offset copy or
subtraction, tag literal and two output slots. The embedding adds the half
length or copies an index. Tabulation and summation read a stored dimension.
The product reads one stored side bound and dispatches the verified kernel. -/
def run (s : Seed) {A B : Type} {f : A → B} (p : Op F f) (x : A) : Result B :=
  match p with
  | .basic c => c.run x
  | .invert => ⟨if x = 0 then 0 else x⁻¹, 1 + 1 + 1⟩
  | .nonzero => ⟨decide (x ≠ 0),1⟩
  | .bit => ⟨if x then 1 else 0,1+1⟩
  | .both => ⟨x.1 && x.2,1⟩
  | .tag p => ⟨decide (p = x),1⟩
  | .same => ⟨decide (x.1 = x.2),1⟩
  | .equal => ⟨decide (x.1 = x.2),1⟩
  | .length => ⟨x.length,1⟩
  | .pick => ⟨if x.1 then x.2.1 else x.2.2,1+1⟩
  | .embed p => ⟨atHalf p x,1+1⟩
  | .separate => ⟨splitHalf x,1+1+1+1+2⟩
  | .pair u v =>
    let a := u.run s x
    let b := v.run s x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := u.run s x
    let b := v.run s a.value
    ⟨b.value,a.cost+b.cost+1⟩
  | @tab _ _ _ _ _ n _ u =>
    let z := tabulate (Bound.given n) fun i => u.run s (x,i)
    ⟨z.value,1+z.cost⟩
  | @sum _ _ _ _ n _ u =>
    let z := addUp (Bound.given n) fun i => u.run s (x,i)
    ⟨z.value,1+z.cost⟩
  | @product _ _ _ L _ _ _ _ _ _ _ =>
    let z := s.run L x.1 x.2
    ⟨Matrix.of z.value,1+1+z.cost⟩

def work (s : Seed) {A B : Type} {f : A → B} (p : Op F f) : ℕ :=
  match p with
  | .basic c => c.work
  | .invert => 3
  | .nonzero | .both | .tag _ | .same | .equal | .length => 1
  | .bit | .pick | .embed _ => 2
  | .separate => 6
  | .pair u v => u.work s + v.work s + 2
  | .seq u v => u.work s + v.work s + 1
  | @tab _ _ _ _ _ n _ u => 1 + loopCost n (u.work s)
  | @sum _ _ _ _ n _ u => 1 + loopCost n (u.work s)
  | @product _ _ _ L m n k _ _ _ _ => 2 + s.work F L m n k

theorem run_eq {s : Seed} (hs : Good s) {A B : Type} {f : A → B} (p : Op F f) (x : A) :
    p.run s x = ⟨f x, p.work s⟩ := by
  induction p with
  | basic c => exact c.run_eq x
  | invert =>
    simp only [run, work]
    split
    · rename_i h; rw [h,inv_zero]
    · rfl
  | pair u v iu iv => simp only [run, iu, iv, work]
  | seq u v iu iv => simp only [run, iu, iv, work]
  | tab u hu => simp only [run, hu, tabulate_uniform, work]
  | sum u hu => simp only [run, hu, addUp_uniform, work]
  | product hl hm hn hk =>
    simp only [run, work, hs hl hm hn hk]
    rw [Seed.run_eq]
  | _ => rfl

end Op
end FastLDMI.MM.Schur
