import Rank2.CheckRank.Post

/-! An exact symbolic description of one path of an algebraic tree.
Conditions on temporaries are imposed only on the branch that runs. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit

abbrev PathTree (n p m d : ℕ) := Tree (Addr (Report n p m)) d
abbrev Candidate (n p m : ℕ) := PathTree n p m (size n p m)

variable {n p m d : ℕ} {K : Type} [Field K]

def symLit (c : Bool) : Tm := if c then .one else .zero

def symOp (o : Arith) (s t : Tm) : Tm :=
  match o with
  | .add => .add s t
  | .sub => .add s (.neg t)
  | .mul => .mul s t
  | .div => .mul s (.inv t)

theorem eval_lit (x : ℕ → K) (c : Bool) :
    (symLit c).eval x = if c then 1 else 0 := by cases c <;> rfl

theorem eval_op [DecidableEq K] (x : ℕ → K) (o : Arith) (s t : Tm) :
    (symOp o s t).eval x = o.eval (s.eval x) (t.eval x) := by
  cases o
  · rfl
  · exact (sub_eq_add_neg ..).symm
  · rfl
  · by_cases h : t.eval x = 0 <;> simp [Arith.eval,symOp,Tm.eval,h,div_eq_mul_inv]

def interp (x : ℕ → K) (v : Fin d → Tm) : Fin d → K := fun i => (v i).eval x

theorem interp_extend (x : ℕ → K) (s : Tm) (v : Fin d → Tm) :
    interp x (Tree.attach s v) = Tree.attach (s.eval x) (interp x v) := by
  funext i
  cases i using Fin.cases <;> simp [interp]

def forward (full : Bool) (ok : Tm → Fml) :
    {d : ℕ} → PathTree n p m d → (Fin d → Tm) → Fml
  | _, .ret y, _ => post n p m full y
  | _, .literal c q, v =>
    let s := symLit c
    .and (ok s) (forward full ok q (Tree.attach s v))
  | _, .binary o i j q, v =>
    let s := symOp o (v i) (v j)
    .and (ok s) (forward full ok q (Tree.attach s v))
  | _, .split i q r, v =>
    let z := Fml.eq (v i) .zero
    .or (.and z (forward full ok q v)) (.and (.not z) (forward full ok r v))

/-- The first registers name input coordinates. -/
def start (d : ℕ) : Fin d → Tm := fun i => .var i.val

theorem interp_start (x : ℕ → K) (d : ℕ) :
    interp x (start d) = (fun i : Fin d => x i.val) := rfl

end Rank2.Synth
