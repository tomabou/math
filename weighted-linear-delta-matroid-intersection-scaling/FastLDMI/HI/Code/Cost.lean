import FastLDMI.HI.Code.Fields

/-!
# Time recurrences of the loop instructions

Each loop owns its output. In particular a numerical directory is
a private array with a default value outside its allocated interval.
Its construction computes the largest address first, initializes all
slots through that address, then scans the payload. The only changing
values visible to a scatter body are the current contents of its one
destination. No persistent array update is assumed.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {A B U : Type}

/-- A scalar scan: open, test, and close the loop. For each item pay for
indexing, increment, another test and storing the result or reduction. -/
def visit (l : List U) (t : U → ℕ) :=
  4 + (l.map (fun x => t x + 4)).sum

def searchTime (f : U → Option A) (t : U → ℕ) : List U → ℕ
  | [] => 1
  | x::xs => t x + 5 + match f x with | some _ => 1 | none => searchTime f t xs

def foldTime (step : U → B → B) (t : U → B → ℕ) (b : B) : List U → ℕ
  | [] => 1
  | x::xs =>
    let s := xs.foldr step b
    foldTime step t b xs + t x s + 5

def repeatStep (step : A → A ⊕ B) : ℕ → A → A ⊕ B
  | 0,x => inl x
  | n+1,x =>
    match step x with
    | inl y => repeatStep step n y
    | inr y => inr y

def repeatTime (step : A → A ⊕ B) (t : A → ℕ) : ℕ → A → ℕ
  | 0,_ => 2
  | n+1,x =>
    t x + 4 + match step x with
    | inl y => repeatTime step t n y
    | inr _ => 1

def scatterStep (slot : U → ℕ) (put : U → B → B) (i : U) (a : ℕ → B) : ℕ → B :=
  Function.update a (slot i) (put i (a (slot i)))

def scatter (slot : U → ℕ) (put : U → B → B) (base : B) (l : List U) : ℕ → B :=
  l.foldr (scatterStep slot put) (fun _ => base)

def scatterTime (slot : U → ℕ) (key : U → ℕ) (put : U → B → B)
    (t : U → B → ℕ) (base : B) (l : List U) :=
  visit l (fun i => key i + 2) + visit (List.range (Bins.peak slot l + 1)) (fun _ => 1) +
    foldTime (scatterStep slot put) (fun i a => key i + t i (a (slot i)) + 3) (fun _ => base) l

/-- The prefix scan initializes the first entry then writes one new
entry per iteration (two reads, addition, write, loop test, successor). -/
def offsetsTime (n : ℕ) := 4 + n * 6

/-- At every iteration read a vertex, its key, and the current cursor.
Write the output, increment and store the cursor, test and advance.
The output is first initialized; the input cursor array is private. -/
def distributeTime (n : ℕ) {U : Type} (l : List U) :=
  visit (List.range n) (fun _ => 1) + visit l (fun _ => 6)

/-- A bit array, initialized false then filled by scanning the list.
Each listed key reads the old bit, writes the new one and increments
the population by the indicator that the key was new. -/
def markTime (n : ℕ) (l : List U) :=
  2 + visit (List.range n) (fun _ => 1) + visit l (fun _ => 4)

/-- Computing both fresh lines of an updated vertex. Three outer
arrays are rebuilt, with references retained for unchanged vertices. -/
def refreshTime [DecidableEq U] (l : List U) (s : Finset U) (t : U → U → ℕ) :=
  3 + visit l (fun i => 12 + if i ∈ s then
    visit l (t i) + visit l (fun j => t j i) else 0)

end FastLDMI.HI.Code
