import FastLDMI.Audit.Product
import FastLDMI.Audit.MatrixLoops.Product

/-! One tag dispatch per input frame. Every tabulation uses a counter. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Program

variable {F A B : Type} [Field F] {m n k a b c r h : ℕ}

def localRun (p : Program F A B) (x : A) := MatrixLoops.execute p.code x

theorem localRun_eq (p : Program F A B) (x : A) : localRun p x = p.run x :=
  MatrixLoops.execute_exact _ _

def tipAt (z : Task F a b c r 0) : Result (Mat F (a^0) (b^0)) :=
  let u : Program F (Task F a b c r 0) (Task F a b c r 0) := arg
  let x := u.right.right.left
  let y := u.right.right.right
  let s := u.left
  let body := tab s.cols.up
    (mul (x.up.up.cell snd.up s.tip.up.up) (y.up.up.cell s.tip.up.up snd))
  let d := MatrixLoops.execute (Code.rows (F := F)) z.1
  let out := MatrixLoops.table d.value (fun i => localRun body (z,i)) (fun _ => none)
  ⟨out.value,(1+1+1)+d.cost+1+out.cost⟩

theorem tipAt_eq (x : Task F a b c r 0) : tipAt x = Product.tipAt x := by
  simp only [tipAt,Product.tipAt,MatrixLoops.execute_exact,localRun_eq,MatrixLoops.table_exact]

def step (next : Task F a b c r h → Result (Mat F (a^h) (b^h)))
    (z : Task F a b c r (h+1)) : Result (Mat F (a^(h+1)) (b^(h+1))) :=
  let u : Program F (Task F a b c r (h+1)) (Task F a b c r (h+1)) := arg
  let w := localRun u.right.left.right.right z
  let y := MatrixLoops.table (Bound.given r) (fun i =>
    let p := localRun (prepare a b c r h) (z,i)
    let t := next p.value
    (⟨t.value,p.cost+t.cost+1⟩ : Result _)) (fun _ => none)
  let e := localRun (collect a b c r h) (z.1,w.value,y.value)
  ⟨e.value,(1+1+1)+(w.cost+(1+y.cost)+2)+2+e.cost+1⟩

theorem step_eq (next : Task F a b c r h → Result (Mat F (a^h) (b^h)))
    (x : Task F a b c r (h+1)) : step next x = Product.step next x := by
  simp only [step,Product.step,localRun_eq,MatrixLoops.table_exact]

def climb : {h : Nat} → Task F a b c r h → Result (Mat F (a^h) (b^h))
  | _,(.tip,x) => tipAt (.tip,x)
  | _,(.node u v w s,x) => step (fun y => climb y) (.node u v w s,x)
termination_by h _ => h

theorem climb_eq (x : Task F a b c r h) : climb x = Product.climb x := by
  induction h with
  | zero =>
    rcases x with ⟨_|_,y⟩
    rw [climb,Product.climb,tipAt_eq]
  | succ h ih =>
    rcases x with ⟨_|⟨u,v,w,s⟩,y⟩
    rw [climb,Product.climb,show (fun z : Task F a b c r h => climb z) =
      (fun z => Product.climb z) from funext ih,step_eq]

def multiply (s : Seed) (N : Nat) (X : Mat F m k) (Y : Mat F k n) : Result (Mat F m n) :=
  let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
  let z := localRun (padded s.tables m n k d.value.height) (d.value.stack,(X,Y))
  let y := climb z.value
  let out := localRun (resize (extent m) (extent n) (arg (F := F))) y.value
  ⟨out.value,d.cost+1+2+(z.cost+y.cost+1+out.cost+1)⟩

theorem multiply_exact (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    multiply s N X Y = s.run N X Y := by
  rw [← Product.run_exact]
  simp only [multiply,Product.run,climb_eq,localRun_eq]

def bank (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) : Result (Mat F m n) :=
  let d := Bank.choose b.steps N k
  let z := multiply (b.seeds d.value) N X Y
  ⟨z.value,d.cost+1+1+1+z.cost⟩

theorem bank_exact (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    bank b N X Y = b.run N X Y := by
  simp only [bank,multiply_exact,Bank.run]

end FastLDMI.Audit.LiveMM
