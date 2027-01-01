import FastLDMI.Audit.MatrixLoops.Product
import FastLDMI.Audit.Field.Launch

/-! # Unary field tests and counted loops in generalized inversion -/

namespace FastLDMI.Audit.MatrixLoops
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n : ℕ}

/-- The field instructions follow FieldCheck.execute. In particular
inversion first tests its operand. A wired primitive directly consumes
the preceding result. The product, table and sum instructions here use
the counter implementation. -/
def operate (z : F → Bool) (s : Seed) {A B : Type} {f : A → B}
    (p : Op F f) (x : A) : Result B :=
  match p with
  | .basic c => execute c x
  | .invert => ⟨if z x then 0 else 1/x, 1+1+1+1⟩
  | .nonzero => ⟨decide (z x = false), 1+1⟩
  | .bit => ⟨if x then 1 else 0,1+1⟩
  | .both => ⟨x.1 && x.2,1⟩
  | .tag p => ⟨decide (p = x),1⟩
  | .same => ⟨decide (x.1.val = x.2.val),1⟩
  | .equal => ⟨decide (x.1 = x.2),1⟩
  | .length => ⟨x.length,1⟩
  | .pick => ⟨if x.1 then x.2.1 else x.2.2,1+1⟩
  | .embed p => ⟨atHalf p x,1+1+1⟩
  | .separate => ⟨splitHalf x,1+1+1+1+1+2⟩
  | .pair u v =>
    let a := operate z s u x
    let b := operate z s v x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := operate z s u x
    let b := operate z s v a.value
    ⟨b.value,a.cost+b.cost+(if FieldCheck.wired v then 0 else 1)⟩
  | @Op.tab _ _ _ _ _ n _ u =>
    let r := table (Bound.given n) (fun i => operate z s u (x,i)) (fun _ => none)
    ⟨r.value,1+r.cost⟩
  | @Op.sum _ _ _ _ n _ u =>
    let r := sum (Bound.given n) fun i => operate z s u (x,i)
    ⟨r.value,1+r.cost⟩
  | @Op.product _ _ _ L _ _ _ _ _ _ _ =>
    let r := multiply s L x.1 x.2
    ⟨Matrix.of r.value,1+1+r.cost⟩

theorem operate_exact (z : F → Bool) (s : Seed) {f : A → B} (p : Op F f) (x : A) :
    operate z s p x = FieldCheck.execute z s p x := by
  induction p with
  | basic c => exact execute_exact c x
  | pair u v hu hv => simp only [operate,hu,hv,FieldCheck.execute]
  | seq u v hu hv => simp only [operate,hu,hv,FieldCheck.execute]
  | tab u hu => simp only [operate,hu,table_exact,FieldCheck.execute]
  | sum u hu => simp only [operate,hu,sum_exact,FieldCheck.execute]
  | product => simp only [operate,multiply_exact,FieldCheck.execute]
  | _ => rfl

def start (z : F → Bool) (s : Seed) (p : Entry F A B m n) (x : A) : Result B :=
  let d := dimensions m n
  let y := operate z s (p d.value.height (fits m n).1 (fits m n).2.1).code (d.value.stack,x)
  ⟨y.value,2+2+1+d.cost+1+2+2+1+y.cost⟩

theorem start_eq (z : F → Bool) (s : Seed) (p : Entry F A B m n) (x : A) :
    start z s p x = FieldCheck.launchZero z s p x := by
  simp only [start,operate_exact,FieldCheck.launchZero]

def inverseEntry : Entry F (Rect F m n) (Rect F n m) m n :=
  fun h _ _ => solution m n h

theorem inverse_installed :
    FieldCheck.installed (inverseEntry (F := F) (m := m) (n := n)) := by
  intro h d _ _
  exact FieldCheck.solution_ok (d := d) (fun _ h => Or.inr (Or.inr h))
    (Or.inl rfl) (Or.inr (Or.inl rfl))

theorem generalized_exact (test : ∀ a, z a = true ↔ a = 0) (s : Seed) (x : Rect F m n) :
    start z s inverseEntry x = generalized s x := by
  rw [start_eq,FieldCheck.launch_exact test s inverse_installed]
  rfl

theorem inverse_task (test : ∀ a, z a = true ↔ a = 0) (s : Seed)
    (x : Rect F m n) (g : Rect F n m) (t : ℕ) :
    inverseTask s x g t ↔ start z s inverseEntry x = ⟨g,t⟩ := by
  rw [generalized_exact test]
  rfl

theorem eliminate_exact (test : ∀ a, z a = true ↔ a = 0) (s : Seed) (x : Rect F m n) :
    start z s report x = eliminate s x :=
  (start_eq z s report x).trans (FieldCheck.eliminate_exact test s x)

theorem principal_exact (test : ∀ a, z a = true ↔ a = 0)
    (s : Seed) (b : Flags m) (x : Sq F m) :
    start z s pivotEntry (x,b) = principal s b x :=
  (start_eq z s pivotEntry (x,b)).trans (FieldCheck.principal_exact test s b x)

end FastLDMI.Audit.MatrixLoops
