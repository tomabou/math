import Init

/-!
# Why a full correction is retained inside one maximal shell

A numerical check of the thirteen-vertex example in the section on
simultaneous corrections. All tests use the Lean kernel and no solver
or generated trace. The two edges of each input pair have distinct
names even when endpoints coincide with those of other pairs.
-/

namespace GMP.CorrectionExample

inductive Slot where
  | Au₁ | Av₁ | Au₂ | Av₂ | Au₃ | Av₃
  | Bu₁ | Bv₁ | Bu₂ | Bv₂
  | Cu₁ | Cv₁ | Cu₂ | Cv₂ | Cu₃ | Cv₃
  | Cu₄ | Cv₄ | Cu₅ | Cv₅ | Cu₆ | Cv₆
  | σ₀ | σ₁ | σ₂ | bud | tip | z₁ | z₂ | r₂ | r₃
  deriving DecidableEq, BEq

open Slot
abbrev Pair := Slot × Slot
abbrev Table := Slot → Slot → Bool
abbrev Cut := Slot → Nat → Bool

def start : List Pair := [(Au₂,Av₂),(Bu₂,Bv₂),(Cu₂,Cv₂),(Cu₄,Cv₄),(Cu₆,Cv₆)]
def later : List Pair := [(Au₁,Av₁),(Au₃,Av₃),(Bu₁,Bv₁),(Cu₁,Cv₁),(Cu₃,Cv₃),(Cu₅,Cv₅)]
def input := start ++ later
def backward : List Pair := later.drop 1
def best : List Pair := [(Bu₂,Bv₂),(Au₁,Av₁),(Au₃,Av₃),(Cu₁,Cv₁),(Cu₃,Cv₃),(Cu₅,Cv₅)]
def slots (ps : List Pair) := ps.flatMap fun p => [p.1,p.2]
def sources := [σ₀,σ₁,σ₂]

/-- Vertices a through j are 0 through 9. Vertices printed as
0,1,2 have indices 10,11,12. The completion vertex has index 13. -/
def ends : Slot → Nat × Nat
  | Au₂ | Av₁ => (10,0)
  | Av₂ => (10,1)
  | Bu₂ | Bv₁ => (10,2)
  | Bv₂ => (10,3)
  | Cu₂ | Cv₁ => (10,4)
  | Cv₂ | Cu₃ => (10,5)
  | Cu₄ | Cv₃ => (10,6)
  | Cv₄ | Cu₅ => (10,7)
  | Cu₆ | Cv₅ => (10,8)
  | Cv₆ => (10,9)
  | Au₁ => (10,12)
  | Au₃ => (1,0)
  | Av₃ => (3,9)
  | Bu₁ => (1,12)
  | Cu₁ => (11,12)
  | σ₀ => (13,10)
  | σ₁ => (13,11)
  | σ₂ => (13,12)
  | _ => (0,0)

/-- A dual cut per tree label. Each cut reads the corresponding
tree column only. This also gives the path entries on all other labels. -/
def crosses (d : Cut) (x y : Slot) := d x (ends y).1 != d x (ends y).2
def identity (d : Cut) (L : List Slot) :=
  L.all fun x => L.all fun y => crosses d x y == (x == y)
def matrix (d : Cut) : Table := fun x y => crosses d x y != crosses d y x

def old : Cut
  | σ₀, v => v ≤ 10
  | σ₁, v => v == 11
  | σ₂, v => v == 12
  | x, v => (slots start).contains x && v == (ends x).2

def newTree : Cut
  | Au₁, v => v == 11 || v == 12
  | Av₁, v => v == 0 || v == 1
  | Au₃, v => v == 1
  | Bv₂, v => v == 3 || v == 9
  | Cu₁, v => v == 11
  | x, v => (slots best).contains x && v == (ends x).2

def after (r : Slot) : Cut :=
  fun x v => if x == r then v == 13 else newTree x (if v == 13 then (ends r).2 else v)

def reverseCuts : Cut
  | Bu₁, v => v == 11 || v == 12
  | Cu₁, v => v == 11
  | x, v => (slots backward).contains x && v == (ends x).2

theorem initial_bases :
    identity old (slots start ++ sources) = true ∧
    identity reverseCuts (slots backward) = true := by decide +kernel

theorem improved_bases :
    (sources.all fun r => identity (after r) (r :: slots best)) = true := by decide +kernel

/-- Seven parallel conflicts and two cycles. -/
def forbidden := [[Au₂,Av₁],[Bu₂,Bv₁],[Cu₂,Cv₁],[Cv₂,Cu₃],
    [Cu₄,Cv₃],[Cv₄,Cu₅],[Cu₆,Cv₅],[Au₂,Av₂,Au₃],[Au₁,Av₁,Au₃,Bu₁]]

def incident (v : Nat) (x : Slot) := ((ends x).1 == v) != ((ends x).2 == v)
def parity (xs : List Slot) (f : Slot → Bool) := xs.foldl (fun b x => b != f x) false

theorem cycles :
    (forbidden.all fun xs => !xs.isEmpty && decide xs.Nodup &&
      (List.range 13).all fun v => !(parity xs (incident v))) = true := by decide +kernel

def sameEdge (x y : Slot) := ends x == ends y || ends x == (ends y).swap
def samePair (p q : Pair) :=
  (sameEdge p.1 q.1 && sameEdge p.2 q.2) || (sameEdge p.1 q.2 && sameEdge p.2 q.1)

/-- Both cardinalities are preserved by simplification of a copy. -/
theorem reduction :
    ((slots input).all fun x => (ends x).1 != (ends x).2 &&
      (ends x).1 < 13 && (ends x).2 < 13) = true ∧
    ((List.range 13).all fun v => (slots input).any (incident v)) = true ∧
    (input.all fun p => !(sameEdge p.1 p.2) && (input.filter (samePair p)) == [p]) = true := by
  decide +kernel

def screen (ps : List Pair) :=
  ps.foldl (fun s p =>
    if forbidden.any (fun c => c.all (slots (p :: s)).contains) then s else p :: s) []

/-- All rejected prefixes contain a displayed dependence.
All accepted prefixes are subsets of the certified forests above. -/
theorem greedy :
    screen input = start.reverse ∧ screen input.reverse = backward := by decide +kernel

theorem leaves :
    [11,5,7,9].map (fun v => (slots input).filter (incident v)) =
    [[Cu₁],[Cv₂,Cu₃],[Cv₄,Cu₅],[Cv₆,Av₃]] := by decide +kernel

/-- A six-pair forest on thirteen vertices covers 1,f,h,j.
The leaf constraints and the indicated forbidden sets force its entire mask. -/
theorem forced (a₂ b₂ c₂ c₄ c₆ a₁ a₃ b₁ c₁ c₃ c₅ : Nat)
    (count : 6 ≤ a₂+b₂+c₂+c₄+c₆+a₁+a₃+b₁+c₁+c₃+c₅)
    (cover : 1 ≤ c₁ ∧ 1 ≤ c₂+c₃ ∧ 1 ≤ c₄+c₅ ∧ 1 ≤ c₆+a₃)
    (avoid : c₂+c₁ ≤ 1 ∧ c₄+c₃ ≤ 1 ∧ c₆+c₅ ≤ 1 ∧ a₂+a₃ ≤ 1 ∧
      b₂+b₁ ≤ 1 ∧ a₁+a₃+b₁ ≤ 2) :
    a₂ = 0 ∧ b₂ = 1 ∧ c₂ = 0 ∧ c₄ = 0 ∧ c₆ = 0 ∧
    a₁ = 1 ∧ a₃ = 1 ∧ b₁ = 0 ∧ c₁ = 1 ∧ c₃ = 1 ∧ c₅ = 1 := by omega

def changes (u v : List Pair) :=
  (u.filter fun x => !v.contains x) ++ (v.filter fun x => !u.contains x)

set_option exponentiation.threshold 2000 in
theorem size_and_policy :
    (changes start best).length = 9 ∧ best.length = start.length + 1 ∧
    13 * input.length = 143 ∧ 13 * backward.length = 65 ∧
    65 < 143 ∧ 2 * 65 + 2 < 169 ∧
    169^3 < 9^13 ∧ 9^2000 ≤ 169^999 ∧
    3^160 * 9^64 ≤ 169^63 ∧ 169^63 < 4^160 * 9^64 ∧ 169 / (9*9) = 2 := by
  decide +kernel

/-! ## Search and commitment -/

def K₀ := matrix old
def contacts (K : Table) (xs ys : List Slot) : List Pair :=
  xs.flatMap fun x => (ys.filter (K x)).map (x,·)

/-- Remove a whole pair on its first discovery. Each encounter in
the equalities below contains a single slot, so no immediate insertion. -/
def grow (K : Table) : List Slot → List Pair → List Pair
  | [], _ => []
  | x :: xs, ps => contacts K [x] (slots ps) ++
      grow K xs (ps.filter fun p => !(K x p.1 || K x p.2))

def first := [Av₁,Bv₁,Cv₁]
def second := [Av₂,Bv₂,Cv₂]
def rest := [(Cu₄,Cv₄),(Cu₆,Cv₆),(Cu₅,Cv₅)]
def roundTwo := [(Cu₄,Cv₄),(Cu₆,Cv₆),(Au₃,Av₃),(Cu₃,Cv₃),(Cu₅,Cv₅)]

theorem discovery :
    grow K₀ sources input = [(σ₀,Au₁),(σ₀,Bu₁),(σ₁,Cu₁)] ∧
    contacts K₀ first sources = [] ∧
    grow K₀ first (start ++ [(Au₃,Av₃),(Cu₃,Cv₃),(Cu₅,Cv₅)]) =
      [(Av₁,Au₂),(Bv₁,Bu₂),(Cv₁,Cu₂)] ∧
    contacts K₀ second first = [] ∧
    grow K₀ second roundTwo = [(Av₂,Au₃),(Cv₂,Cu₃)] ∧
    contacts K₀ [Av₃,Cv₃] second = [(Av₃,Bv₂)] := by decide +kernel

def armA := [Au₁,Av₁,Au₂,Av₂,Au₃,Av₃]
def armB := [Bu₁,Bv₁,Bu₂,Bv₂]
def inside := armA ++ armB
def d (z : Slot) := inside.contains z && K₀ σ₀ z
def l (z : Slot) := !(inside.contains z) && K₀ z Au₁
def K (x y : Slot) :=
  if x == bud then y == tip || l y
  else if y == bud then x == tip || l x
  else if x == tip then d y
  else if y == tip then d x
  else ((K₀ x y != (l x && d y)) != (d x && l y))

def third := [Av₃,Cv₃,Au₃]
def fourth := [Bu₂,Au₂]
def across (xs ys : List Slot) :=
  (contacts K xs ys).filter fun e => !(inside.contains e.1 && inside.contains e.2)

/-- After the join the high/low pairs of levels are (3,2),(4,1),(5,0)
at date five, and (4,3),(5,2) at date seven. -/
theorem join :
    (slots input ++ sources).filter d = [Au₁,Bu₁] ∧
    (slots input ++ sources).filter l = [σ₀,σ₂] ∧
    across third second ++ across fourth first ++ across [Bu₁] sources = [] ∧
    grow K third rest = [(Av₃,Cv₆),(Cv₃,Cu₄)] ∧
    across (fourth ++ [Cu₆,Cv₄]) third ++ across [Bu₁] second = [] := by decide +kernel

/-- The path after a reversal, omitting the common source, bud and tip. -/
def reverseArm (p q : List Slot) (x : Slot) :=
  q ++ ((p.dropWhile (· != x)).drop 1).reverse ++ [x]
def reversed := [reverseArm armA armB Au₃, reverseArm armB armA Bu₂,
                  reverseArm armA armB Au₂, reverseArm armB armA Bu₁]

theorem levels :
    reversed.map (fun p => p.length / 2) = [3,4,4,5] ∧
    (changes start best).filter (fun q => inside.contains q.1) =
      [(Au₂,Av₂),(Au₁,Av₁),(Au₃,Av₃)] ∧
    (reverseArm armA armB Au₃).contains Bu₁ = true := by decide +kernel

/-- Parity of the perfect matchings by pairing the first remaining
vertex with each possible mate. Fuel is the number of pairs. -/
def pf : Nat → List Slot → Bool
  | 0, xs => xs.isEmpty
  | _+1, [] => true
  | k+1, x :: xs => parity (xs.filter (K x)) (fun y => pf k (xs.erase y))

def cofactor := (tip :: armA).filter fun z => pf 3 ((tip :: armA).erase z)

theorem one_unit : cofactor = [Av₃] := by decide +kernel

/-- Contacts at complementary levels, including the two private links.
The ordinary column is also checked before restricting levels. -/
def entry (x y : Slot) :=
  (x == z₁ && y == r₂) || (x == z₂ && y == r₃) ||
    (!(inside.contains x && inside.contains y) && K x y)
def eye (x y c d : Slot) :=
  entry x c && !(entry x d) && !(entry y c) && entry y d

theorem pivots :
    eye σ₀ σ₁ bud Cu₁ = true ∧ eye z₁ Cv₁ r₂ Cu₂ = true ∧
    eye z₂ Cv₂ r₃ Cu₃ = true ∧ eye Av₃ Cv₃ Cv₆ Cu₄ = true ∧
    eye Cu₆ Cv₄ Cv₅ Cu₅ = true := by decide +kernel

/-- The direct Schur calculation uses the last identity pivot.
The column for Bu₁ has no ordinary contacts outside the shell. -/
def actual := (entry Au₂ Bu₁ != (entry Au₂ Cv₅ && entry Cu₆ Bu₁)) !=
              (entry Au₂ Cu₅ && entry Cv₄ Bu₁)

theorem direct :
    actual = false ∧ entry Au₂ Cv₅ = false ∧ entry Au₂ Cu₅ = false ∧
    ((slots input ++ sources ++ [bud]).filter (fun y => entry y Bu₁)) = [] := by
  decide +kernel

/-! ## Applying the one-shell correction formula -/

def name : Slot → List Slot
  | Bu₁ => [Bu₁,Au₁]
  | bud => [Au₁]
  | Au₁ | tip => []
  | x => [x]

def dot (a b : List Slot) := parity a b.contains
def form (M : Table) (a b : List Slot) := parity a fun x => parity b (M x)
def full (z : Slot) := armA.filter fun i => form K₀ (name z) [i]

/-- The levels on the committed arm. The three upper slots use
the other arm and the reversed suffix. -/
def grade : Slot → Nat
  | Av₁ => 1
  | Av₂ => 2
  | Av₃ => 3
  | Bu₁ => (reverseArm armB armA Bu₁).length / 2
  | x => (reverseArm armA armB x).length / 2

def candidate (z : Slot) := armA.filter fun i => grade i + grade z == 5

/-- Here the cofactor and the anchor are both the unit at Av₃.
The last summand implements the normalization of the candidate. -/
def short (z : Slot) :=
  let c := candidate z
  let use := form K₀ (name z) c
  let kernel := form K₀ (name z) cofactor
  (if use then c else []) ++ (if kernel != (use && dot cofactor c) then [Av₃] else [])

theorem offsets :
    grade Au₂ = 4 ∧ grade Bu₁ = 5 ∧
    candidate Au₂ = [Av₁] ∧ candidate Bu₁ = [] ∧
    full Au₂ = [Av₁,Au₃] ∧ full Bu₁ = [Av₂] ∧
    short Au₂ = [Av₁] ∧ short Bu₁ = [] := by
  unfold short
  rw [one_unit]
  decide +kernel

def lift (z : Slot) (h : List Slot) :=
  ((name z).filter fun i => !(slots (changes start best)).contains i) ++ h

/-- Use the same offsets inside the lifted vectors and in the two
cross terms. The surviving source r can be any of the three. -/
def corrected (r : Slot) (h g : List Slot) :=
  let t := form (matrix (after r)) (lift Au₂ h) (lift Bu₁ g)
  (((t != dot h (name Bu₁)) != dot (name Au₂) g) != entry Au₂ Bu₁) !=
    form K₀ (name Au₂) (name Bu₁)

def four (r : Slot) :=
  [corrected r (full Au₂) (full Bu₁), corrected r (short Au₂) (full Bu₁),
   corrected r (full Au₂) (short Bu₁), corrected r (short Au₂) (short Bu₁)]

/-- Full, left-short, right-short, both-short. The last value is
wrong for the residual entry, irrespective of the surviving source.
This does not assert that an aggregate search must query this entry. -/
theorem discrepancy :
    actual = false ∧
    four σ₀ = [actual,actual,actual,!actual] ∧
    four σ₁ = [actual,actual,actual,!actual] ∧
    four σ₂ = [actual,actual,actual,!actual] := by
  obtain ⟨_,_,_,_,u,v,g,h⟩ := offsets
  unfold four
  rw [u,v,g,h,direct.1]
  decide +kernel

end GMP.CorrectionExample

#print axioms GMP.CorrectionExample.discrepancy
