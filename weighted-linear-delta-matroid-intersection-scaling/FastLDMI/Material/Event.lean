import FastLDMI.Material.Run

/-!
# The update stream

A stream consists of alternating scalar writes and single-hub fan
congruences. Collecting the stream into an initial list of writes
and one trailing list per fan costs only a linear pass.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

structure Gate (K : Type) (n : ℕ) where
  hub : Fin n
  row : Fin n → K
  zone : Flags n
  broad : Bool

inductive Event (K : Type) (n : ℕ)
  | write (w : Ink K n)
  | fan (g : Gate K n)

structure Line (K : Type) (n : ℕ) where
  gate : Gate K n
  tail : List (Ink K n)

structure Code (K : Type) (n : ℕ) where
  head : List (Ink K n)
  body : List (Line K n)

def Gate.matrix (g : Gate K n) := fork g.hub g.row

def Event.step (A : Sq K n) : Event K n → Sq K n
  | .write w => paint A w
  | .fan g => g.matrixᵀ * A * g.matrix

def execute (A : Sq K n) (xs : List (Event K n)) := xs.foldl Event.step A

def Line.action (A : Sq K n) (l : Line K n) :=
  fill (l.gate.matrixᵀ * A * l.gate.matrix) l.tail

def Code.answer (c : Code K n) (A : Sq K n) := c.body.foldl Line.action (fill A c.head)

def prepend : Event K n → Code K n → Code K n
  | .write w, c => ⟨w::c.head,c.body⟩
  | .fan g, c => ⟨[],⟨g,c.head⟩::c.body⟩

def collect (xs : List (Event K n)) : Code K n := xs.foldr prepend ⟨[],[]⟩

theorem prepend_answer (A : Sq K n) (x : Event K n) (c : Code K n) :
    (prepend x c).answer A = c.answer (Event.step A x) := by
  cases x <;> rfl

theorem collect_answer (A : Sq K n) (xs : List (Event K n)) :
    (collect xs).answer A = execute A xs := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    change (prepend x (collect xs)).answer A = execute (Event.step A x) xs
    rw [prepend_answer,ih]

theorem execute_append (A : Sq K n) (xs ys : List (Event K n)) :
    execute A (xs++ys) = execute (execute A xs) ys := List.foldl_append

theorem execute_writes (A : Sq K n) (ws : List (Ink K n)) :
    execute A (ws.map Event.write) = fill A ws := by
  induction ws generalizing A with
  | nil => rfl
  | cons w ws ih => exact ih _

def collectRun : List (Event K n) → Result (Code K n)
  | [] => ⟨⟨[],[]⟩,1+1+1+2⟩
  | x::xs =>
    let t := collectRun xs
    ⟨prepend x t.value,1+1+1+t.cost+1+1+2+2+1+2⟩

omit [Field K] in
theorem collect_eq (xs : List (Event K n)) :
    collectRun xs = ⟨collect xs,5+12*xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectRun,ih,List.length_cons,collect,List.foldr_cons]
    congr 1
    omega

end
end FastLDMI.Material
