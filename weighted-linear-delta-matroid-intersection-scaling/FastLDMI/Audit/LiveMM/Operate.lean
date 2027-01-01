import FastLDMI.Audit.LiveMM.Product
import FastLDMI.Audit.MatrixLoops.Generalized
import FastLDMI.Audit.Stack

/-! The local Schur instructions invoke the product stack directly. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def operate (z : F → Bool) (s : Seed) {A B : Type} {f : A → B}
    (p : Op F f) (x : A) : Result B :=
  match p with
  | .basic c => MatrixLoops.execute c x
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
    let r := MatrixLoops.table (Bound.given n) (fun i => operate z s u (x,i)) (fun _ => none)
    ⟨r.value,1+r.cost⟩
  | @Op.sum _ _ _ _ n _ u =>
    let r := MatrixLoops.sum (Bound.given n) fun i => operate z s u (x,i)
    ⟨r.value,1+r.cost⟩
  | @Op.product _ _ _ L _ _ _ _ _ _ _ =>
    let r := multiply s L x.1 x.2
    ⟨Matrix.of r.value,1+1+r.cost⟩

theorem operate_eq (z : F → Bool) (s : Seed) {f : A → B} (p : Op F f) (x : A) :
    operate z s p x = MatrixLoops.operate z s p x := by
  induction p with
  | pair u v hu hv => simp only [operate,hu,hv,MatrixLoops.operate]
  | seq u v hu hv => simp only [operate,hu,hv,MatrixLoops.operate]
  | tab u hu => simp only [operate,hu,MatrixLoops.operate]
  | sum u hu => simp only [operate,hu,MatrixLoops.operate]
  | product => simp only [operate,multiply_exact,MatrixLoops.operate,MatrixLoops.multiply_exact]
  | _ => rfl

def call (z : F → Bool) (s : Seed) (e : Expr F A B) : Audit.Stack.Proc A B :=
  fun x => operate z s e.code x

theorem call_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) {D : ℕ → Prop}
    {e : Expr F A B} (r : FieldCheck.ready D e) : call z s e = e.run s := by
  funext x
  exact (operate_eq z s e.code x).trans <|
    (MatrixLoops.operate_exact z s e.code x).trans (FieldCheck.execute_exact hz s r x)

end FastLDMI.Audit.LiveMM
