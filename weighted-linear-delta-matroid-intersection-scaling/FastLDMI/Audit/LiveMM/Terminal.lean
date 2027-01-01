import FastLDMI.Audit.LiveMM.Operate

/-! The scalar inverse tests its operand once. Its wire and branch are separate from tag dispatch. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur
open FastLDMI.Audit.Stack (Proc bind both tested TipInput tipIndex)

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def one (p : Proc ((A × Fin 1) × Fin 1) F) : Proc A (Sq F 1) := fun x =>
  let y := MatrixLoops.table (Bound.given 1) (fun i =>
    let w := MatrixLoops.table (Bound.given 1) (fun j => p ((x,i),j)) (fun _ => none)
    (⟨w.value,1+w.cost⟩ : Result _)) (fun _ => none)
  ⟨Matrix.of y.value,1+y.cost⟩

omit [Field F] [DecidableEq F] in
theorem one_eq (p : Proc ((A × Fin 1) × Fin 1) F) : one p = Audit.Stack.one p := by
  funext x
  simp only [one,Audit.Stack.one,MatrixLoops.table_exact]

def invert (z : F → Bool) (p : Proc A F) : Proc A F := fun x =>
  let a := p x
  ⟨if z a.value then 0 else 1 / a.value, a.cost + (1+1+1+1)⟩

theorem invert_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (p : Proc A F) :
    invert z p = bind p (Op.invert.run s) := by
  funext x
  simp only [invert,Audit.Stack.bind,Op.run,hz,one_div,Nat.add_assoc]

def terminal (z : F → Bool) (s : Seed) : Proc (Env F 0) (Sq F 1) :=
  let p : Expr F (Env F 0) (Fin 1) := Expr.fst.pipe tip
  let key : Proc (TipInput F) (Fin 1) := bind (call z s Expr.fst)
    (bind (call z s Expr.fst) tipIndex)
  let mat : Expr F (TipInput F) (Sq F 1) := Expr.snd.up.up
  let row : Proc (TipInput F) (Fin 1 → F) :=
    bind (both (call z s mat) key) (MatrixLoops.execute (Code.read (F := F)))
  let cell := bind (both row (call z s p.up.up)) (MatrixLoops.execute (Code.read (F := F)))
  one (invert z cell)

theorem terminal_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) :
    terminal z s = Audit.Stack.tipBody s tipIndex := by
  simp only [terminal,one_eq,invert_eq hz s]
  rfl

end FastLDMI.Audit.LiveMM
