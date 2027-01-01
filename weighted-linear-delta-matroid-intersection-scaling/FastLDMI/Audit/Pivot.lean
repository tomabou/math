import FastLDMI.Audit.Static

/-!
The compact pivot interpreter calls the direct recursive elimination
procedure and the finite vector of multiplication templates. It keeps
the concrete compacted mask, including its computed length.
-/
namespace FastLDMI.Audit.Static
open MM MM.Schur Coefficients

variable {F A B : Type} [Field F] [DecidableEq F] {m : ℕ}

def execute (s : Fixed) (d : Registry) {A B : Type} :
    Pipeline F A B → A → Result B
  | .basic e,x => e.run s.seed x
  | .solve,x =>
    let y := Audit.Stack.run s.seed x
    ⟨y.value,1+y.cost⟩
  | @Pipeline.product _ _ _ L _ _ _ _ _ _,x =>
    let y := d.run (L+1) x.1 x.2
    ⟨Matrix.of y.value,1+1+1+y.cost⟩
  | .pair l r,x =>
    let y := execute s d l x
    let z := execute s d r x
    ⟨(y.value,z.value),y.cost+z.cost+2⟩
  | .pipe l r,x =>
    let y := execute s d l x
    let z := execute s d r y.value
    ⟨z.value,y.cost+z.cost+1⟩

theorem execute_exact (s : Fixed) (d : Registry) (p : Pipeline F A B) (x : A) :
    execute s d p x = p.run s.seed d.bank x := by
  induction p with
  | basic => rfl
  | solve => simp only [execute,Pipeline.run,Audit.Stack.run_exact]
  | product => simp only [execute,Pipeline.run,registry_exact]
  | pair l r h k => simp only [execute,Pipeline.run,h,k]
  | pipe l r h k => simp only [execute,Pipeline.run,h,k]

def pivot (s : Fixed) (d : Registry) (b : Flags m) (x : Sq F m) :=
  let u := compact b
  let y := execute s d (selected (compact_chosen b).le) (x,u.value.index)
  (⟨y.value,u.cost+1+2+2+1+y.cost⟩ : Result (Bool × Sq F m))

theorem pivot_exact (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    pivot (fixed s) (registry d) b x = compressed s d b x := by
  simp only [pivot,execute_exact,seed_fixed,bank_registry]
  rfl

theorem pivot_task (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m)
    (y : Bool × Sq F m) (t : ℕ) :
    compressedTask s d (x,b) y t ↔ pivot (fixed s) (registry d) b x = ⟨y,t⟩ := by
  rw [pivot_exact]
  rfl

end FastLDMI.Audit.Static
