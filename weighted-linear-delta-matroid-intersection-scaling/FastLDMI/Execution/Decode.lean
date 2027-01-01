import FastLDMI.Global.Concrete.Listing

/-!
# Reading the literal description at compile time

The parser recovers each separately addressable tensor. It checks dimensions
before returning an array. Parsing takes place before execution. Its input
contains fixed integers and never includes field elements, weights or
dimensions of a particular instance.
-/

namespace FastLDMI.Global.Concrete.Listing

variable {A B : Type} {a b c r n : ℕ}

def readArray (n : ℕ) (g : B → Option A) (l : List B) : Option (Fin n → A) := do
  let t ← l.mapM g
  if h : t.length = n then return fun i => t.get (Fin.cast h.symm i)
  else none

theorem mapM_inverse {f : A → B} {g : B → Option A} (h : ∀ x, g (f x) = some x)
    (l : List A) : (l.map f).mapM g = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h,ih]

theorem readArray_array {f : A → B} {g : B → Option A} (h : ∀ x, g (f x) = some x)
    (x : Fin n → A) : readArray n g (array f x) = some x := by
  have e : array f x = (List.ofFn x).map f := by
    simp [array,List.map_ofFn,Function.comp_def]
  rw [e]
  simp only [readArray,mapM_inverse h,Option.bind_eq_bind,Option.bind]
  rw [dif_pos (List.length_ofFn (f:=x))]
  exact congrArg some (funext fun i => by simp)

def readGrid (r a b : ℕ) : Grid → Option (MM.Tensor ℤ r a b) :=
  readArray r (readArray a (readArray b some))

theorem readGrid_grid (x : MM.Tensor ℤ r a b) :
    readGrid r a b (grid x) = some x :=
  readArray_array (readArray_array (readArray_array (fun _ => rfl))) x

def readBlock : Block → Option MM.Seed
  | ((q,a,b,c,r),x,y,z) => do
    if h : 2 ≤ q then
      let X ← readGrid r a c x
      let Y ← readGrid r c b y
      let Z ← readGrid r a b z
      return ⟨q,h,a,b,c,r,X,Y,Z⟩
    else none

theorem readBlock_block (s : MM.Seed) : readBlock (block s) = some s := by
  rcases s with ⟨q,h,a,b,c,r,x,y,z⟩
  simp [block,readBlock,h,readGrid_grid]

def readDirectory : Directory → Option MM.Bank
  | (k,l) => do
    if h : 0 < k then
      let s ← readArray (k+1) readBlock l
      return ⟨k,h,s⟩
    else none

theorem readDirectory_directory (d : MM.Bank) :
    readDirectory (directory d) = some d := by
  rcases d with ⟨k,h,l⟩
  simp [directory,readDirectory,h,readArray_array readBlock_block]

def readPackage : Package → Option MM.Kernels
  | (x,y,z) => do
    let a ← readBlock x
    let b ← readBlock y
    let c ← readDirectory z
    return ⟨a,b,c⟩

theorem readPackage_package (s : MM.Kernels) :
    readPackage (package s) = some s := by
  simp [readPackage,package,readBlock_block,readDirectory_directory]

end FastLDMI.Global.Concrete.Listing
