import Init

/-!
# Seven vertices, three cofactor positions, two original edge labels

This checks the numerical example after the two-original-coordinates lemma.
The order of the six pairs, the three source edges and the two fresh
insertions is specified here. This is a direct calculation for that order.
The general solver may choose different representatives of components.
-/

namespace GMP.Crossed

inductive Slot where
  | C₀ | C₁ | D₀ | D₁ | A₀ | A₁ | B₀ | B₁ | F₀ | F₁ | L₀ | L₁
  | σ₀ | σ₅ | σ₆ | ξ | τ | b | t
  deriving DecidableEq, BEq

open Slot

abbrev Edge := Slot × Slot
abbrev Table := Slot → Slot → Bool

def input : List Edge :=
  [(C₀,C₁), (D₀,D₁), (A₀,A₁), (B₀,B₁), (F₀,F₁), (L₀,L₁)]

def sources : List Slot := [σ₀,σ₅,σ₆]

/-- The new vertex `o` is 7. Auxiliary positions have zero columns initially. -/
def ends : Slot → Nat × Nat
  | C₀ | A₁ | F₁ => (0,1)
  | C₁ | B₁ => (0,2)
  | D₀ | L₁ => (0,3)
  | D₁ => (0,4)
  | A₀ => (1,5)
  | B₀ => (0,5)
  | F₀ => (4,5)
  | L₀ => (5,6)
  | σ₀ => (7,0)
  | σ₅ => (7,5)
  | σ₆ => (7,6)
  | _ => (0,0)

/-- In the completion of C,D by the three spokes, every branch except
`σ₀` ends at a leaf. The component below `σ₀` is the star on 0 through 4. -/
def below : Slot → Nat → Bool
  | C₀, v => v == 1
  | C₁, v => v == 2
  | D₀, v => v == 3
  | D₁, v => v == 4
  | σ₀, v => v < 5
  | σ₅, v => v == 5
  | σ₆, v => v == 6
  | _, _ => false

def crosses (x y : Slot) : Bool :=
  below x (ends y).1 != below x (ends y).2

def K₀ (x y : Slot) : Bool :=
  crosses x y != crosses y x

/-- The cuts give the identity matrix on all tree columns. -/
theorem basis_columns :
    let tree := [C₀,C₁,D₀,D₁,σ₀,σ₅,σ₆]
    tree.all (fun x => tree.all fun y => crosses x y == (x == y)) = true := by
  decide +kernel

def pairs (xs : List Edge) : List Slot := xs.flatMap fun e => [e.1,e.2]

/-- The following seven forbidden subsets suffice to rule out every
larger choice except B,F,L. The first five are parallel pairs. -/
def obstructions : List (List Slot) :=
  [[C₀,A₁],[C₁,B₁],[C₀,F₁],[D₀,L₁],[A₁,F₁],[A₀,A₁,B₀],[D₁,F₀,B₀]]

/-- Check directly that every obstruction is a nonempty dependence
of binary incidence columns. -/
theorem dependences :
    (obstructions.all fun c =>
      !c.isEmpty && decide c.Nodup && (List.range 7).all fun v =>
        c.foldl (fun a x => ((a != ((ends x).1 == v)) != ((ends x).2 == v))) false == false)
      = true := by
  decide +kernel

def start : List Edge := [(C₀,C₁),(D₀,D₁)]
def best : List Edge := [(B₀,B₁),(F₀,F₁),(L₀,L₁)]

def passes (xs : List Edge) : Bool :=
  !(obstructions.any fun c => c.all (pairs xs).contains)

def subsets : List Edge → List (List Edge)
  | [] => [[]]
  | e :: es =>
    let ss := subsets es
    ss ++ ss.map (e :: ·)

/-- Dual cuts of the proposed final tree rooted at 0. -/
def belowBest (x : Slot) (v : Nat) : Bool :=
  match x with
  | B₀ => v == 4 || v == 5 || v == 6
  | F₀ => v == 4
  | _ => v == (ends x).2

theorem best_columns :
    (pairs best).all (fun x => (pairs best).all fun y =>
      (belowBest x (ends y).1 != belowBest x (ends y).2) == (x == y)) = true := by
  decide +kernel

/-- Among all 64 subsets the only improvement has three pairs and
replaces both old pairs. Thus its symmetric difference has size five. -/
theorem alternatives :
    (subsets input).length = 64 ∧
    ((subsets input).filter fun s => s.length > start.length && passes s) = [best] ∧
    start.length + best.length = 5 ∧ best.all (fun p => !(start.contains p)) = true := by
  decide +kernel

/-- Every rejected prefix contains an obstruction. Every accepted
prefix lies in one of the two trees certified above. -/
def screen (order : List Edge) :=
  order.foldl (fun s p => if passes (p :: s) then p :: s else s) []

theorem two_orders : screen input = start.reverse ∧ screen input.reverse = best := by
  decide +kernel

def contacts (K : Table) (xs ys : List Slot) : List Edge :=
  xs.flatMap fun x => (ys.filter (K x)).map fun y => (x,y)

/-- Each discovery in this example has just one adjacent entrance.
Remove its whole pair before scanning the next predecessor. -/
def grow : List Slot → List Edge → List Edge
  | [], _ => []
  | x :: xs, unseen =>
    contacts K₀ [x] (pairs unseen) ++
      grow xs (unseen.filter fun p => !(K₀ x p.1 || K₀ x p.2))

def first : List Slot := [A₁,B₁,F₁,L₁]

theorem discoveries :
    grow sources input = [(σ₀,A₀),(σ₀,B₀),(σ₀,F₀),(σ₅,L₀)] ∧
    contacts K₀ first sources = [] ∧
    grow first [(C₀,C₁),(D₀,D₁)] = [(A₁,C₀),(L₁,D₀)] ∧
    contacts K₀ [C₁,D₁] first = [(C₁,B₁)] := by
  decide +kernel

/-- Formula for a fresh insertion at `σ₀`. Boolean inequality is addition
in the binary field. The first row and column of a new pair are its bud. -/
def insertAtRoot (K : Table) (U : List Slot) (g bud tip : Slot) : Table :=
  let l := fun z => !(U.contains z) && K z g
  let d := fun z => U.contains z && K z σ₀
  fun x y =>
    if x == bud then y == tip || l y
    else if y == bud then x == tip || l x
    else if x == tip then d y
    else if y == tip then d x
    else ((K x y != (l x && d y)) != (d x && l y))

def U₁ := [C₀,C₁,A₀,A₁,B₀,B₁]
def K₁ := insertAtRoot K₀ U₁ A₀ ξ τ
def U₂ := U₁ ++ [ξ,τ,F₀,F₁]
def K₂ := insertAtRoot K₁ U₂ ξ b t
def H := U₂ ++ [t]

/-- Remaining level pairs at date three are (2,1) and (3,0).
Only the displayed blossom block can meet both lists in a pair. -/
def eligible (K : Table) (block third : List Slot) : List Edge :=
  (contacts K [C₁,D₁,C₀] first ++ contacts K third sources).filter fun e =>
    !(block.contains e.1 && block.contains e.2)

theorem insertions :
    U₁.filter (K₀ σ₀) = [A₀,B₀] ∧
    eligible K₁ (U₁ ++ [ξ,τ]) [B₀] = [(C₀,F₁)] ∧
    U₂.filter (K₁ σ₀) = [ξ,F₀] ∧
    eligible K₂ (H ++ [b]) [B₀,F₀] = [] := by
  decide +kernel

/-- The common prefix ends at the source. Start both arms just after it
and include each fresh bud and tip in the prefix in the new paths. -/
def unroll (arm other : List Slot) (z : Slot) : List Slot :=
  other ++ ((arm.dropWhile (· != z)).drop 1).reverse ++ [z]

def armC := [A₀,A₁,C₀,C₁]
def armB := [B₀,B₁]
def armF := [F₀,F₁]
def nextC := [ξ,τ] ++ unroll armC armB C₀
def pathB := [σ₀,b,t,ξ,τ] ++ unroll armB armC B₀
def pathξ := [σ₀,b,t] ++ unroll nextC armF ξ
def pathF := [σ₀,b,t] ++ unroll armF nextC F₀

def level (path : List Slot) : Nat :=
  (path.filter (pairs input).contains).length / 2

theorem paths :
    nextC = [ξ,τ,B₀,B₁,C₁,C₀] ∧
    pathF = [σ₀,b,t,ξ,τ,B₀,B₁,C₁,C₀,F₁,F₀] ∧
    level nextC = 2 ∧ level pathB = 3 ∧ level pathξ = 3 ∧ level pathF = 3 := by
  decide +kernel

/-- Paths alternate actual contacts and mate steps, with the mate
step allowed in either direction. -/
def alternating : List Slot → Bool
  | [x] => sources.contains x
  | z :: y :: x :: xs =>
      let ps := input ++ [(ξ,τ),(b,t)]
      (ps.contains (z,y) || ps.contains (y,z)) && K₂ x y && alternating (x :: xs)
  | _ => false

/-- Paths to all positions of H after the two splices. -/
def route : Slot → List Slot
  | C₀ => [σ₀,b,t] ++ nextC
  | C₁ => [σ₀,b,t,ξ,τ] ++ armC
  | A₀ => [σ₀,b,t,ξ,τ] ++ unroll armC armB A₀
  | A₁ => [σ₀,b,t,ξ,τ,A₀,A₁]
  | B₀ => pathB
  | B₁ => [σ₀,b,t,ξ,τ] ++ armB
  | ξ => pathξ
  | τ => [σ₀,b,t,ξ,τ]
  | F₀ => pathF
  | F₁ => [σ₀,b,t] ++ armF
  | t => [σ₀,b,t]
  | _ => []

theorem path_contacts :
    (H.all fun x => alternating (route x).reverse &&
      (route x).getLast? == some x && decide (route x).Nodup) = true ∧
    H.map (fun x => level (route x)) = [2,2,3,1,3,1,3,0,3,1,0] := by
  decide +kernel

/-- Read an alternating matrix once per unordered pair, in list order. -/
def upper (K : Table) : List Slot → List Edge
  | [] => []
  | x :: xs => contacts K [x] xs ++ upper K xs

/-- The slots of B,C,F and all auxiliary positions in H, with the two
isolated edges first and then the five positions of the contact path. -/
def inside := [C₀,F₁,C₁,B₁,B₀,τ,ξ,t,F₀]

def change := inside ++ [D₁,D₀,L₁,L₀,b,σ₀,σ₅]

def localEdges : List Edge :=
  [(C₀,F₁),(C₁,B₁),(B₀,τ),(τ,ξ),(ξ,t),(t,F₀)]

theorem local_contacts : upper K₂ inside = localEdges := by decide +kernel

theorem full_contacts : upper K₂ change = localEdges ++
    [(t,b),(F₀,D₁),(D₀,L₁),(L₀,σ₅),(b,σ₀),(b,σ₅)] := by
  decide +kernel

/-- Edges always point forward in the order `xs`. At the first free
vertex, try every possible mate still present. Each perfect matching
therefore occurs once, even if we deleted a position of the original list. -/
def matchings (edges : List Edge) : List Slot → List Slot → List (List Edge)
  | [], _ => [[]]
  | x :: xs, used =>
    if used.contains x then matchings edges xs used
    else
      (edges.filter fun e => e.1 == x && xs.contains e.2 && !(used.contains e.2)).flatMap
        fun e => (matchings edges xs (e.2 :: used)).map (e :: ·)

/-- Count before taking parity, in the order of the given list.
Over the binary field the Pfaffian is the parity of perfect matchings.
The cofactor at `z` is therefore computed after deleting just `z`. -/
def counts (vertices : List Slot) (edges : List Edge) : List (Slot × Nat) :=
  vertices.map fun z => (z,(matchings edges (vertices.erase z) []).length)

theorem cofactor_counts : counts inside (upper K₂ inside) =
    [(C₀,0),(F₁,0),(C₁,0),(B₁,0),(B₀,1),(τ,0),(ξ,1),(t,0),(F₀,1)] := by
  rw [local_contacts]
  decide +kernel

def support (counts : List (Slot × Nat)) : List Slot :=
  (counts.filter fun z => z.2 % 2 == 1).map Prod.fst

theorem cofactor : support (counts inside (upper K₂ inside)) = [B₀,ξ,F₀] := by
  rw [cofactor_counts]
  decide +kernel

/-- Both local selections use three original pairs and the tip is at level zero. -/
def projected (xs : List Slot) :=
  xs.filter fun x => level (route x) == 3

theorem projected_cofactor :
    projected (support (counts inside (upper K₂ inside))) = [B₀,ξ,F₀] := by
  rw [cofactor]
  decide +kernel

/-- External representation as a binary matrix. Move the retired head
to the bud, replace the second head by the sum, and zero the tip. -/
def update (S : Table) (g h bud tip : Slot) : Table :=
  fun x y =>
    if x == bud then S g y
    else if x == h then S g y != S h y
    else if x == g || x == tip then false
    else S x y

def S₁ := update (fun x y => x == y) A₀ B₀ ξ τ
def S₂ := update S₁ ξ F₀ b t

def labels (x : Slot) := (pairs input ++ sources).filter (S₂ x)

theorem representatives :
    labels B₀ = [A₀,B₀] ∧ labels ξ = [] ∧ labels F₀ = [A₀,F₀] := by
  decide +kernel

def decoded (xs : List Slot) :=
  (pairs input ++ sources).filter fun y => xs.foldl (fun a x => a != S₂ x y) false

/-- Every nonzero cofactor is already at level three, as computed in
`paths`. Thus the level projection retains all three terms in this sum. -/
theorem original_support :
    decoded (projected (support (counts inside (upper K₂ inside)))) = [B₀,F₀] := by
  rw [projected_cofactor]
  decide +kernel

def witness : List Edge :=
  [(C₀,F₁),(C₁,B₁),(B₀,τ),(ξ,t),(F₀,D₁),(D₀,L₁),(L₀,σ₅),(b,σ₀)]

theorem only_matching : matchings (upper K₂ change) change [] = [witness] := by
  rw [full_contacts]
  decide +kernel

theorem one_crossing :
    (matchings (upper K₂ change) change []).map (fun m =>
      m.filter fun e => H.contains e.1 != H.contains e.2) = [[(F₀,D₁)]] := by
  rw [only_matching]
  decide +kernel

/-- Compare with the smaller alternating table after removing the older
auxiliary pair. Its two-by-two submatrix has ones off the diagonal. -/
def eliminate (K : Table) : Table := fun x y =>
  ((K x y != (K x ξ && K τ y)) != (K x τ && K ξ y))

theorem shorter_path :
    K₂ ξ τ = true ∧ upper (eliminate K₂) ((inside.erase ξ).erase τ) =
      [(C₀,F₁),(C₁,B₁),(B₀,t),(t,F₀)] := by
  decide +kernel

/-! A second local selection in the same shell exhibits the need to
project to the correct level. We make no claim about an exterior
matching for this selection. -/

def other := [C₀,A₀,C₁,B₁,B₀,τ,ξ,t,A₁]

theorem local_paths :
    (pathF.drop 2).Perm inside ∧ (pathB.drop 2).Perm other ∧
    change.Perm (pairs (start ++ best) ++ [ξ,τ,b,t,σ₀,σ₅]) := by
  decide +kernel

theorem other_contacts : upper K₂ other =
    [(C₀,A₀),(C₀,A₁),(A₀,τ),(C₁,B₁),(B₀,τ),(τ,ξ),(ξ,t)] := by
  decide +kernel

theorem other_cofactor : support (counts other (upper K₂ other)) = [A₀,B₀,A₁] := by
  rw [other_contacts]
  decide +kernel

/-- Omitting the level projection would leave three original edge labels.
The level-one term A₁ disappears and the retired A₀ contributes zero. -/
theorem projection_matters :
    let w := support (counts other (upper K₂ other))
    decoded w = [A₀,A₁,B₀] ∧ projected w = [A₀,B₀] ∧
    decoded (projected w) = [A₀,B₀] := by
  rw [other_cofactor]
  decide +kernel

/-- Finally evaluate the level-projected support for every local
selection. Within H the tip is at level zero, so the requested level is
the number of selected pairs. The matching recursion ignores endpoints
outside the selected list, which remains in the original order of H. -/
def evaluate (edges : List Edge) (q : List Edge) : List Slot :=
  let vertices := H.filter fun z => [ξ,τ,t].contains z || (pairs q).contains z
  let w := support (counts vertices edges)
  decoded (w.filter fun z => level (route z) == q.length)

def options := subsets [(C₀,C₁),(A₀,A₁),(B₀,B₁),(F₀,F₁)]

theorem all_local_selections : options.map (evaluate (upper K₂ H)) =
    [[],[F₁],[B₁],[], [A₁],[],[],[], [],[C₁],[C₀],[B₀,F₀], [C₁],[],[A₀,B₀],[]] := by
  have entries : upper K₂ H =
      [(C₀,A₀),(C₀,A₁),(C₀,F₁),(C₁,B₁),(A₀,τ),(B₀,τ),(ξ,τ),(ξ,t),(F₀,t)] := by
    decide +kernel
  rw [entries]
  decide +kernel

theorem two_labels :
    (options.map (evaluate (upper K₂ H))).all (fun v => v.length ≤ 2) = true := by
  rw [all_local_selections]
  decide +kernel

end GMP.Crossed
