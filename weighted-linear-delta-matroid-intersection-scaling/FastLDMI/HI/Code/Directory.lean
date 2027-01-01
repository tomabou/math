import FastLDMI.HI.Code.Loops

/-!
# Inverse ranks and level intervals by private array scatters
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "D" => Board T I R K

def peak (z : Schedule T I R) (r : W → ℕ) := Bins.peak (fun y => r y) z.axis.indices

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem axis_count (z : Schedule T I R) : z.axis.indices.length = Fintype.card W :=
  z.axis.length_eq

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem axis_len (z : Schedule T I R) : z.axis.len = Fintype.card W := z.axis.length_eq

def invert :
    Plan z K (fun r : W → ℕ => Directory.reverseRanks r z.axis.indices)
      (fun r => 100*(N + peak z r)) := by
  let i := Cell.right z K (W → ℕ) W
  let k := (Cell.left z K (W → ℕ) W).get i .number
  let put := (i.first (Option W)).use .present
  let base : Cell z K (fun _ : W → ℕ => (none : Option W)) 1 := .op .absent
  let a := Plan.axis z K (W → ℕ) .vertex
  apply (a.scatter base k put).cap
  intro r
  simp only [Lane.axis,axis_count,Atom.ticks,size,peak]
  omega

def levelKey (B : D) (i : W) := if i ∈ B.assigned then B.level i else 0
def lowPut (B : D) (i : W) (x : ℕ) := if i ∈ B.assigned then min (B.rank i) x else x
def highPut (B : D) (i : W) (x : ℕ) := if i ∈ B.assigned then max (B.rank i + 1) x else x

omit [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] in
theorem lower_eq (B : D) (l : List W) :
    scatter (levelKey K B) (lowPut K B) z.axis.len l =
      Directory.lower B.rank B.level B.assigned z.axis.len l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [scatter,List.foldr_cons,scatterStep,levelKey,lowPut,Directory.lower] at ih ⊢
    rw [ih]
    by_cases m : i ∈ B.assigned <;> simp [m]

omit [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] in
theorem upper_eq (B : D) (l : List W) :
    scatter (levelKey K B) (highPut K B) 0 l =
      Directory.upper B.rank B.level B.assigned l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [scatter,List.foldr_cons,scatterStep,levelKey,highPut,Directory.upper] at ih ⊢
    rw [ih]
    by_cases m : i ∈ B.assigned <;> simp [m]

def keyCell : Cell z K (fun p : D × W => levelKey K p.1 p.2) 50 := by
  let B := Cell.left z K D W
  let i := Cell.right z K D W
  exact ((B.assigned i).branch (B.level i) (.op .zNat)).cap (of_decide_eq_true rfl)

def minCell : Cell z K (fun p : (D × W) × ℕ => lowPut K p.1.1 p.1.2 p.2) 100 := by
  let B := (Cell.left z K D W).first ℕ
  let i := (Cell.right z K D W).first ℕ
  let old := Cell.right z K (D × W) ℕ
  let r := B.rank i
  let low := (r.binary old .atMost).branch r old
  exact ((B.assigned i).branch low old).cap (of_decide_eq_true rfl)

def maxCell : Cell z K (fun p : (D × W) × ℕ => highPut K p.1.1 p.1.2 p.2) 100 := by
  let B := (Cell.left z K D W).first ℕ
  let i := (Cell.right z K D W).first ℕ
  let old := Cell.right z K (D × W) ℕ
  let r := (B.rank i).binary (.op .oneNat) .plus
  let high := (r.binary old .atMost).branch old r
  exact ((B.assigned i).branch high old).cap (of_decide_eq_true rfl)

def low :
    Plan z K (fun B : D => Directory.lower B.rank B.level B.assigned z.axis.len z.axis.indices)
      (fun B => 300*(N + peak z (levelKey K B))) := by
  let base : Cell z K (fun _ : D => z.axis.len) 1 := .op (.len .vertex)
  apply ((Plan.axis z K D .vertex).scatter base (keyCell z K) (minCell z K)).fit
  · intro B
    exact lower_eq z K B _
  intro B
  simp only [Lane.axis,axis_count,size,peak]
  omega

def high :
    Plan z K (fun B : D => Directory.upper B.rank B.level B.assigned z.axis.indices)
      (fun B => 300*(N + peak z (levelKey K B))) := by
  let base : Cell z K (fun _ : D => (0 : ℕ)) 1 := .op .zNat
  apply ((Plan.axis z K D .vertex).scatter base (keyCell z K) (maxCell z K)).fit
  · intro B
    exact upper_eq K B _
  intro B
  simp only [Lane.axis,axis_count,size,peak]
  omega

def directory :
    Plan z K (fun B : D => Directory.build z.axis B.rank B.level B.assigned)
      (fun B => 1000*(N + peak z B.rank + peak z (levelKey K B))) := by
  let a := ((Cell.input z K D).use .ranks).plan.seq (invert z K)
  let b := low z K
  let c := high z K
  refine ⟨_,.directory a.run b.run c.run,fun B => ?_⟩
  have h : a.time B ≤ 1+1+1 + 100*(N + peak z B.rank) + 1 := a.le B
  have h₁ := b.le B
  have h₂ := c.le B
  have pos : 0 < N := size.pos
  omega

end FastLDMI.HI.Code
