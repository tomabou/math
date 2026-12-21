import WLMI.Language.Skeleton

/-!
# Dimension preprocessing in the same unit-cost arithmetic model

In this phase only nonnegative indices, booleans and handles to immutable
products, instructions and coin layouts are available. Each constructor
allocates a bounded-size node. Nodes can be shared using their handles.
The grammar has no access to any field elements, weights or random bits.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

inductive SortTag
  | num
  | bit
  | tree
  | draw
  | pair (a b : SortTag)

infixr:72 " ⊠ₛ " => SortTag.pair

abbrev SortTag.El : SortTag → Type
  | .num => ℕ
  | .bit => Bool
  | .tree => Twin.Tree
  | .draw => Draw
  | .pair a b => a.El × b.El

/-- Instruction families with runtime size parameters. -/
inductive Unary
  | read | colors | entries | len | feq | fle | val | inside

inductive Binary
  | index | front | back | separate | combine | quotient | rem

def Unary.make : Unary → ℕ → Instruction
  | .read => .read
  | .colors => .colors
  | .entries => .entries
  | .len => .len
  | .feq => .feq
  | .fle => .fle
  | .val => .val
  | .inside => .inside

def Binary.make : Binary → ℕ → ℕ → Instruction
  | .index => .index
  | .front => .front
  | .back => .back
  | .separate => .separate
  | .combine => .combine
  | .quotient => .quotient
  | .rem => .rem

inductive Prim : SortTag → SortTag → Type
  | copy : Prim X X
  | fst : Prim (X ⊠ₛ Y) X
  | snd : Prim (X ⊠ₛ Y) Y
  | num (n : ℕ) : Prim X .num
  | bit (b : Bool) : Prim X .bit
  | add : Prim (.num ⊠ₛ .num) .num
  | sub : Prim (.num ⊠ₛ .num) .num
  | mul : Prim (.num ⊠ₛ .num) .num
  | div : Prim (.num ⊠ₛ .num) .num
  | mod : Prim (.num ⊠ₛ .num) .num
  | eq : Prim (.num ⊠ₛ .num) .bit
  | le : Prim (.num ⊠ₛ .num) .bit
  | leaf (a : Instruction) : Prim X .tree
  | unary (a : Unary) : Prim .num .tree
  | binary (a : Binary) : Prim (.num ⊠ₛ .num) .tree
  | seq : Prim (.tree ⊠ₛ .tree) .tree
  | pair : Prim (.tree ⊠ₛ .tree) .tree
  | branch : Prim (.tree ⊠ₛ .tree ⊠ₛ .tree) .tree
  | option : Prim (.tree ⊠ₛ .tree ⊠ₛ .tree) .tree
  | sum : Prim (.tree ⊠ₛ .tree ⊠ₛ .tree) .tree
  | table : Prim (.num ⊠ₛ .tree) .tree
  | stream : Prim (.num ⊠ₛ .tree ⊠ₛ .tree) .tree
  | fold : Prim (.num ⊠ₛ .tree ⊠ₛ .tree) .tree
  | unwind : Prim (.tree ⊠ₛ .tree ⊠ₛ .tree) .tree
  | repeatUntil : Prim (.num ⊠ₛ .tree ⊠ₛ .tree) .tree
  | alarm : Prim (.num ⊠ₛ .tree) .tree
  | empty : Prim X .draw
  | fair : Prim X .draw
  | both : Prim (.draw ⊠ₛ .draw) .draw
  | array : Prim (.num ⊠ₛ .draw) .draw

def Prim.eval : {X Y : SortTag} → Prim X Y → X.El → Y.El
  | _,_,.copy,x => x
  | _,_,.fst,x => x.1
  | _,_,.snd,x => x.2
  | _,_,.num n,_ => n
  | _,_,.bit b,_ => b
  | _,_,.add,x => (x.1+x.2:ℕ)
  | _,_,.sub,x => (x.1-x.2:ℕ)
  | _,_,.mul,x => (x.1*x.2:ℕ)
  | _,_,.div,x => (x.1/x.2:ℕ)
  | _,_,.mod,x => (x.1%x.2:ℕ)
  | _,_,.eq,x => decide (x.1=x.2)
  | _,_,.le,x => decide (x.1≤x.2)
  | _,_,.leaf a,_ => Tree.atom a
  | _,_,.unary a,x => Tree.atom (a.make x)
  | _,_,.binary a,x => Tree.atom (a.make x.1 x.2)
  | _,_,.seq,x => Tree.seq x.1 x.2
  | _,_,.pair,x => Tree.pair x.1 x.2
  | _,_,.branch,x => Tree.branch x.1 x.2.1 x.2.2
  | _,_,.option,x => Tree.option x.1 x.2.1 x.2.2
  | _,_,.sum,x => Tree.sum x.1 x.2.1 x.2.2
  | _,_,.table,x => Tree.table x.1 x.2
  | _,_,.stream,x => Tree.stream x.1 x.2.1 x.2.2
  | _,_,.fold,x => Tree.fold x.1 x.2.1 x.2.2
  | _,_,.unwind,x => Tree.unwind x.1 x.2.1 x.2.2
  | _,_,.repeatUntil,x => Tree.repeatUntil x.1 x.2.1 x.2.2
  | _,_,.alarm,x => Tree.alarm x.1 x.2
  | _,_,.empty,_ => Draw.empty
  | _,_,.fair,_ => Draw.fair
  | _,_,.both,x => Draw.pair x.1 x.2
  | _,_,.array,x => Draw.array x.1 x.2

end WLMI.Setup
