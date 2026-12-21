import WLMI.Language.SetupOps

/-!
# Total costed programs for the two dimension indices

A counted loop supplies its counter and accumulator. A complete binary
recursion supplies the current level and node number. Both children
of every internal node are paid for. The second child can inherit a
value assembled after the first child finishes. All recursion depths are computed
by programs and the operator set is closed.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

inductive Gen : SortTag → SortTag → Type
  | atom (p : Prim X Y) : Gen X Y
  | seq (p : Gen X Y) (q : Gen Y Z) : Gen X Z
  | pair (p : Gen X Y) (q : Gen X Z) : Gen X (Y ⊠ₛ Z)
  | branch (c : Gen X .bit) (p q : Gen X Y) : Gen X Y
  | fold (steps : Gen X .num) (initial : Gen X Y)
      (body : Gen (X ⊠ₛ .num ⊠ₛ Y) Y) : Gen X Y
  | walk (depth : Gen X .num) (initial : Gen X Y) (leaf : Gen (X ⊠ₛ .num ⊠ₛ Y) Y)
      (pivot : Gen (X ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y) Y)
      (merge : Gen (X ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) Y) : Gen X Y

variable {X Y Z U V A B : SortTag}

namespace Gen
open Model (addCost)

def iterations {α : Type} (f : ℕ → α → α × ℕ) (v : α × ℕ) : ℕ → α × ℕ
  | 0 => addCost 1 v
  | k+1 =>
    let p := iterations f v k
    addCost (p.2+4) (f k p.1)

def traverse {α : Type} (g : ℕ → α → α × ℕ) (p : ℕ → ℕ → α → α × ℕ)
    (f : ℕ → ℕ → α → α → α × ℕ) : ℕ → ℕ → α → α × ℕ
  | 0,i,x => addCost 2 (g i x)
  | k+1,i,x =>
    let a := traverse g p f k (2*i+1) x
    let y := p k i a.1
    let b := traverse g p f k (2*i) y.1
    addCost (a.2+y.2+b.2+15) (f k i a.1 b.1)

/-- Nodes with up to three operands allow for the tag and separate
single-word stores of each operand. -/
def ticks : {X Y : SortTag} → Prim X Y → ℕ
  | _,_,.leaf _ | _,_,.unary _ | _,_,.binary _ => 4
  | _,_,.seq | _,_,.pair | _,_,.table | _,_,.alarm | _,_,.both | _,_,.array => 3
  | _,_,.branch | _,_,.option | _,_,.sum | _,_,.stream | _,_,.fold
  | _,_,.unwind | _,_,.repeatUntil => 4
  | _,_,_ => 1

theorem ticks_pos (p : Prim X Y) : 0 < ticks p := by cases p <;> simp [ticks]
theorem ticks_le (p : Prim X Y) : ticks p ≤ 4 := by cases p <;> simp [ticks]

def run : {X Y : SortTag} → Gen X Y → X.El → Y.El × ℕ
  | _,_,.atom p,x => (p.eval x,ticks p)
  | _,_,.seq p q,x =>
    let y := run p x
    addCost y.2 (run q y.1)
  | _,_,.pair p q,x =>
    let y := run p x
    let z := run q x
    ((y.1,z.1),y.2+z.2+1)
  | _,_,.branch c p q,x =>
    let b := run c x
    addCost (b.2+1) (if b.1 then run p x else run q x)
  | _,_,.fold n a b,x =>
    let v := run n x
    addCost (v.2+1) (iterations (fun i y => run b (x,i,y)) (run a x) v.1)
  | _,_,.walk n z a p b,x =>
    let v := run n x
    let y := run z x
    addCost (v.2+y.2+1) (traverse (fun i w => run a (x,i,w))
      (fun k i w => run p (x,k,i,w)) (fun k i u w => run b (x,k,i,u,w)) v.1 0 y.1)

end Gen

abbrev Compiler := Gen (.num ⊠ₛ .num) (.draw ⊠ₛ .tree)

end WLMI.Setup
