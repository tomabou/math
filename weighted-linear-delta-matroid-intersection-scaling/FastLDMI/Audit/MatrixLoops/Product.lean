import FastLDMI.Audit.MatrixLoops.Counter

/-! # Executing all tabulations and sums in a product with counters -/

namespace FastLDMI.Audit.MatrixLoops
open MM

variable {F : Type} {m n k : ℕ}

section
variable [Zero F] [One F] [Add F] [Sub F] [Mul F]

/-- Use the original primitive instructions and replace every composite
instruction recursively. A new table has no initialized cells at entry. -/
def execute {A B : Type} {f : A → B} (p : Code F f) (x : A) : Result B :=
  match p with
  | .arg => ⟨x,1⟩
  | .fst => ⟨x.1,1⟩
  | .snd => ⟨x.2,1⟩
  | .zero => ⟨0,1⟩
  | .one => ⟨1,1⟩
  | .add => ⟨x.1 + x.2,1⟩
  | .sub => ⟨x.1 - x.2,1⟩
  | .mul => ⟨x.1 * x.2,1⟩
  | .extent n => ⟨Bound.given n,1⟩
  | .joinIdx => ⟨join x,1+1⟩
  | .highIdx => ⟨high x,1⟩
  | .lowIdx => ⟨low x,1⟩
  | .rows => ⟨x.rows,1+1+1⟩
  | .cols => ⟨x.cols,1+1+1⟩
  | .mid => ⟨x.mid,1+1+1⟩
  | .parent => ⟨x.parent,1+1+1⟩
  | .tipIndex => ⟨x.tipIndex,1+1+1⟩
  | .read => ⟨x.1 x.2,1⟩
  | .clip => ⟨clipped x,1+1+1⟩
  | .pair u v =>
    let a := execute u x
    let b := execute v x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := execute u x
    let b := execute v a.value
    ⟨b.value,a.cost+b.cost+1⟩
  | .tab d u =>
    let b := execute d x
    let z := table b.value (fun i => execute u (x,i)) (fun _ => none)
    ⟨z.value,b.cost+z.cost⟩
  | .sum d u =>
    let b := execute d x
    let z := sum b.value (fun i => execute u (x,i))
    ⟨z.value,b.cost+z.cost⟩
  | @Code.pack _ _ _ _ _ _ _ _ r _ p =>
    let z := table (Bound.given r) (fun i => execute (p i) x) (fun _ => none)
    ⟨z.value,1+z.cost⟩

theorem execute_exact {A B : Type} {f : A → B} (p : Code F f) (x : A) :
    execute p x = p.run x := by
  induction p with
  | pair u v hu hv => simp only [execute,hu,hv,Code.run]
  | seq u v hu hv => simp only [execute,hu,hv,Code.run]
  | tab d u hd hu => simp only [execute,hd,hu,table_exact,Code.run]
  | sum d u hd hu => simp only [execute,hd,hu,sum_exact,Code.run]
  | pack p hp => simp only [execute,hp,table_exact,Code.run]
  | _ => rfl

def multiply (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) : Result (Mat F m n) :=
  let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
  let z := execute (Program.full (F := F) s.tables m n k d.value.height).code
    (d.value.stack,(X,Y))
  ⟨z.value,d.cost+1+2+z.cost⟩

theorem multiply_exact (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    multiply s N X Y = s.run N X Y := by
  unfold multiply
  simp only [execute_exact]
  rfl

end

variable [Field F]

def bank (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) : Result (Mat F m n) :=
  let d := Bank.choose b.steps N k
  let z := multiply (b.seeds d.value) N X Y
  ⟨z.value,d.cost+1+1+1+z.cost⟩

theorem bank_exact (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    bank b N X Y = b.run N X Y := by
  simp only [bank,multiply_exact,Bank.run]

theorem bank_task (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n)
    (Z : Mat F m n) (t : ℕ) :
    b.task N (X,Y) Z t ↔ bank b N X Y = ⟨Z,t⟩ := by
  rw [bank_exact]
  rfl

end FastLDMI.Audit.MatrixLoops
