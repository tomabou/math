import Std

/-!
# Four layers of the connected restart example

The inputs here are the fundamental paths, frozen levels, two insertion
regions, terminal choices and proposed columns from the example.
A path is listed by the names of its tree edges. The calculation starts
before either insertion. It constructs the two new contact tables, takes
mates to obtain successive pivot rows and computes the Schur corrections.

These tests concern the displayed orders on the 99-vertex graph.
The graph-to-path calculation, discovery levels, terminal cofactors and
tie-breaking are outside this test. In the shell-first order the second
chain is a comparison with step five temporarily restored.
-/

namespace GMP.RestartPivots

inductive Slot
  | s0 | s5 | s8 | sg | sh | si | sj
  | A0 | A1 | B0 | B1 | C0 | C1 | D0 | D1 | E0 | E1 | F0 | F1
  | G0 | G1 | L0 | L1 | N0 | N1 | U0 | U1 | V0 | V1
  | W0 | W1 | X0 | X1 | Y0 | Y1 | Z0 | Z1
  | Rg0 | Rg1 | Ri0 | Ri1 | P (j : Nat) (side : Bool)
  | xi | tau | p | q
  | r2 | r3 | r4 | r5 | z1 | z2 | z3 | z4
  deriving BEq, DecidableEq

open Slot

abbrev Table := Slot → Slot → Bool
abbrev Duo := Slot × Slot
abbrev Block := (Bool × Bool) × (Bool × Bool)

/-- The initial tree has all forty spoke pairs. Each of their first
edges occurs only on one of the two bridge paths or on neither. -/
def path : Slot → List Slot
  | A0 | B0 => [G1,s0,s5]
  | A1 => [C0,X0]
  | B1 => [C1]
  | F0 => [s0,s5]
  | F1 => [D0]
  | E0 => [D1]
  | E1 => [C0]
  | L0 => [s5,s8]
  | L1 => [G0]
  | Y0 => [X1]
  | Y1 => [Z0]
  | U0 => [D0,Z1]
  | U1 => [V0]
  | W0 => [sg,sh]
  | W1 => [V1]
  | N0 => [si,sj]
  | N1 => [X0]
  | Rg0 => [s0,sg]
  | Ri0 => [s0,si]
  | Rg1 => [P 1 false,P 2 false]
  | Ri1 => [P 3 false,P 4 false]
  | _ => []

def fundamental (paths : Slot → List Slot) : Table :=
  fun x y => (paths x).contains y || (paths y).contains x

def inner : Slot → Bool
  | A0 | A1 | B0 | B1 | C0 | C1 => true
  | _ => false

def outer : Slot → Bool
  | D0 | D1 | E0 | E1 | F0 | F1 | xi | tau => true
  | x => inner x

/-- Insert at the common source s0. On old slots toggle both
orientations of the rectangle outside × inside. -/
def insert (k : Table) (region : Slot → Bool) (head bud tip : Slot) : Table :=
  let outside := fun z => !region z && k z head
  let inside := fun z => region z && k z s0
  fun x y =>
    if x == bud then y == tip || outside y else
    if y == bud then x == tip || outside x else
    if x == tip then inside y else
    if y == tip then inside x else
    Bool.xor (k x y) ((outside x && inside y) || (outside y && inside x))

def date3 : Table := insert (fundamental path) inner A0 xi tau
def date5 : Table := insert date3 outer F0 p q

/-- The first insertion transfers the contact with G1 to the new bud.
The second separates xi from the source while retaining this contact. -/
theorem insertions :
    date3 G1 xi = true ∧ date3 s0 xi = true ∧ date3 G1 A0 = false ∧
    date5 G1 xi = true ∧ date5 s0 xi = false ∧ date5 s0 p = true ∧
    date5 U0 D0 = true := by decide

/-- Input levels in the frozen table, including the private slots. -/
def level : Slot → Nat
  | s0 | s5 | s8 | sg | sh | si | sj | tau | q => 0
  | A1 | B1 | F1 | L1 | W1 | N1 | Rg1 | Ri1 | z1 => 1
  | C0 | C1 | D1 | G1 | X1 | V0 | z2 => 2
  | A0 | B0 | E0 | E1 | Y1 | U0 | z3 | r5 => 3
  | D0 | Z0 | Z1 | z4 | r4 => 4
  | F0 | Y0 | U1 | xi | r3 => 5
  | G0 | X0 | V1 | r2 => 6
  | L0 | W0 | N0 | Rg0 | Ri0 | p => 7
  | P j side => if j > 4 then 4 else if side then 2 else 6

inductive First | shell | center

def exit1 : First → Slot
  | .shell => z1
  | .center => A1

def exit4 : First → Slot
  | .shell => D0
  | .center => z4

def spoke (j : Nat) : Duo := (P j false,P j true)

def direct : List Duo :=
  [(G0,G1),(X0,X1),(Z0,Z1),(V0,V1),(L0,L1),(Y0,Y1),(U0,U1),
   (W0,W1),(N0,N1),(Rg0,Rg1),(Ri0,Ri1)] ++ (List.range 40).map fun j => spoke (j+1)

def records (f : First) : List Duo :=
  [(p,exit1 f),(r2,z2),(r3,z3),(r4,exit4 f),(r5,xi)] ++ direct

def mate (f : First) (x : Slot) : Slot :=
  match (records f).find? (fun e => e.1 == x || e.2 == x) with
  | some (a,b) => if x == a then b else a
  | none => x

def link (f : First) (x y : Slot) : Bool :=
  match x with
  | r2 => y == exit1 f
  | r3 => y == z2
  | r4 => y == z3
  | r5 => y == exit4 f
  | _ => false

def shell (x : Slot) : Bool := outer x || x == p || x == q

/-- A private entrance links only to the preceding exit. Physical
contacts must cross blocks and have total level seven. -/
def tight (k : Table) (f : First) : Table :=
  fun x y => level x + level y == 7 &&
    (link f x y || link f y x ||
      (k x y && !(shell x && shell y) && mate f x != y))

def entry := tight date5

def block (k : Table) (a b : Duo) : Block :=
  ((k a.1 b.1,k a.1 b.2),(k a.2 b.1,k a.2 b.2))

def eye : Block := ((true,false),(false,true))

/-- Residual for the case where the first two-by-two block is I. -/
def residual (k : Table) (a b : Duo) : Table :=
  fun x y => Bool.xor (Bool.xor (k x y) (k x b.1 && k a.1 y)) (k x b.2 && k a.2 y)

/-- At each depth the first and second chains supply two columns each. -/
def columns : First → List (Duo × Duo)
  | .shell => [((p,W0),(L0,N0)),((r2,V1),(G0,X0)),
      ((r3,U1),(xi,Y0)),((r4,D0),(Z1,Z0))]
  | .center => [((p,W0),(L0,N0)),((X0,V1),(G0,r2)),
      ((Y0,U1),(xi,r3)),((Z0,Z1),(z4,r4))]

def mates (f : First) (a : Duo) : Duo := (mate f a.1,mate f a.2)

def atLevel (i : Nat) (a c : Duo) : Bool :=
  let slots := [a.1,a.2,c.1,c.2]
  slots.eraseDups.length == 4 && slots.all (fun x => level x == i)

/-- Check prices and distinctness on both sides. The last two column
pairs must each form a central record. The two blocks are the first
pivot and the corrected second pivot, in that order. -/
def replay (f : First) (i : Nat) (a c : Duo) :
    List (Duo × Duo) → List (Bool × Block × Block)
  | [] => []
  | (b,d) :: rest =>
    let next := mates f b
    let more := mates f d
    let valid := atLevel i a c && atLevel (7-i) b d &&
      (i != 3 || (next == b.swap && more == d.swap))
    let k := entry f
    (valid,block k a b,block (residual k a b) c d) ::
      replay f (i+1) next more rest

def run (f : First) := replay f 0 (s0,sg) (s5,si) (columns f)

/-- The first four identities are actual pivots. The other four
require access to r5 after height four has closed the shell. -/
theorem shell_first : run .shell = List.replicate 4 (true,eye,eye) := by decide

/-- Starting at the Z record allows both chains without restoring a step. -/
theorem center_first : run .center = List.replicate 4 (true,eye,eye) := by decide

def lastRows := mates .shell (r3,U1)
def lastResidual := residual (entry .shell) lastRows (r4,D0)

/-- Replacing 3d by the old 0d removes D0 from one path. Keeping
the same two insertions then loses the second diagonal entry. -/
theorem old_contact :
    let old := fundamental (fun x => if x == U0 then [Z1] else path x)
    let k := insert (insert old inner A0 xi tau) outer F0 p q
    block (tight k .shell) lastRows (r4,D0) = ((true,false),(false,false)) ∧
    block (entry .shell) lastRows (r4,D0) = eye := by decide

/-- The new contact U0,D0 makes the first central pivot invertible.
The other pivot needs the correction through D0 and U0. -/
theorem correction :
    lastRows = (z3,U0) ∧ mates .shell (xi,Y0) = (r5,Y1) ∧
    entry .shell U0 D0 = true ∧ entry .shell r5 D0 = true ∧
    entry .shell U0 Z1 = true ∧ entry .shell r5 Z1 = false ∧
    lastResidual r5 Z1 = true ∧
    block (entry .shell) (r5,Y1) (Z1,Z0) = ((false,false),(false,true)) ∧
    block lastResidual (r5,Y1) (Z1,Z0) = eye := by decide

def remaining := direct.filter fun e => level e.1 == 4 && level e.2 == 4

def active := (direct.flatMap (fun e => [e.1,e.2])).filter fun x =>
  level x == 3 && x != lastRows.1 && x != lastRows.2

/-- With no fifth step, only one unused direct row remains at level
three. Its residual is zero on one column of every remaining record. -/
theorem closed :
    active = [Y1] ∧
    remaining = (Z0,Z1) :: (List.range 36).map (fun j => spoke (j+5)) ∧
    remaining.length = 37 ∧
    remaining.all (fun e => !(lastResidual Y1 e.2)) = true := by decide

/-- Further input for the fresh table. In the new tree 0 to 5
uses G1,B0 and 0 to 3 uses Z1,U0. -/
def freshPath : Slot → List Slot
  | A0 => [B0]
  | A1 => [E1,X0]
  | C0 => [E1]
  | C1 => [B1]
  | D0 | F1 => [Z1,U0]
  | D1 => [E0]
  | F0 => [G1,B0]
  | V0 => [U1]
  | V1 => [W1]
  | Rg0 => [G1,B0,s5,sh,W0]
  | Ri0 => [G1,B0,s5,si]
  | L0 => path L0
  | L1 => path L1
  | N0 => path N0
  | N1 => path N1
  | Y0 => path Y0
  | Y1 => path Y1
  | Rg1 => path Rg1
  | Ri1 => path Ri1
  | _ => []

/-- A fresh table needs no access to the old private slots. -/
theorem fresh :
    let k := fundamental freshPath
    block k (s5,si) (L0,N0) = eye ∧ block k (L1,N1) (G0,X0) = eye ∧
    block k (G1,X1) (F0,Y0) = eye ∧ block k (F1,Y1) (Z1,Z0) = eye := by decide

end GMP.RestartPivots
