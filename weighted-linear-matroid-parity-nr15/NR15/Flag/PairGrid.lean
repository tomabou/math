import NR15.Flag.RectTiles
import NR15.Flag.BundleRequest

/-! Materialize only the two bilateral rectangles. A side arm of
dark color supplies all its entries and a pale arm supplies only
its entries against dark arms. No in-star probe is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.PairGrid
open NR53 NR15.Run Finset NR15.Root DNS DNS.Spine Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {ι : Type} {T : ι → ℝ} {i j : ℕ}


abbrev Desk := (Ids × Mem Bool) × Mem ℕ × ℕ
abbrev Readings (F : Type) := Mem ℕ × Grid F × Grid F
abbrev Input (F : Type) := Desk × Readings F
abbrev Group := (Ids × Ids) × Ids × Ids
abbrev Job (F : Type) := Input F × Group

def light (x : Desk) (i : ℕ) := decide (x.2.1 i ≠ x.2.2)
def darkSide (x : Desk) (i : ℕ) := light x i && x.1.2 i
def part (x : Desk) (f : ℕ → Bool) := Stack.takeIf f x.1.1 x.1.1.1
def group (x : Desk) : Group :=
  ((x.1.1,part x x.1.2),part x (light x),part x (darkSide x))

def probe (x : Input F) (i j : ℕ) :=
  if x.1.1.2 i then x.2.2.1 (x.2.1 i) j else x.2.2.2 (x.2.1 i) j

def read (x : Input F) (i j : ℕ) :=
  if x.1.1.2 i = x.1.1.2 j then 0 else if light x.1 i then probe x i j
  else if light x.1 j then -probe x j i else 0

def fill (r c : Group → Ids) (x : Job F) :=
  Tile.paste (r x.2) (c x.2) (read x.1)
def sheet (x : Job F) :=
  fill (·.1.1) (·.2.2) x
    (fill (·.2.2) (·.1.1) x
      (fill (·.1.2) (·.2.1) x
        (fill (·.2.1) (·.1.2) x (fun _ _ => 0))))

def cooked (x : Input F) := sheet (x,group x.1)
def seed (x : Input F) : Seed F := ((cooked x,x.1.1.2),x.1.2.1,x.1.1.1)

variable {x : Input F}

theorem admitted (p : i ∈ Tile.names x.1.1.1) (q : j ∈ Tile.names x.1.1.1)
    (a : read x i j ≠ 0) :
    (i ∈ Tile.names (group x.1).1.1 ∧ j ∈ Tile.names (group x.1).2.2) ∨
    (i ∈ Tile.names (group x.1).2.2 ∧ j ∈ Tile.names (group x.1).1.1) ∨
    (i ∈ Tile.names (group x.1).1.2 ∧ j ∈ Tile.names (group x.1).2.1) ∨
    (i ∈ Tile.names (group x.1).2.1 ∧ j ∈ Tile.names (group x.1).1.2) := by
  simp only [Tile.names] at p q
  simp only [Tile.names,group,part,Stack.contents,mem_filter,p,q,true_and,darkSide,Bool.and_eq_true]
  unfold read at a
  cases c : x.1.1.2 i <;> cases d : x.1.1.2 j <;>
    cases l : light x.1 i <;> cases r : light x.1 j <;> simp_all

theorem correct (p : i ∈ Tile.names x.1.1.1) (q : j ∈ Tile.names x.1.1.1) :
    cooked x i j = read x i j := by
  unfold cooked sheet fill
  simp only [Tile.value]
  by_cases t : read x i j = 0
  · simp [t]
  rcases admitted p q t with h|h|h|h <;> simp [h]

end NR15.Flag.Ordered.PairGrid

