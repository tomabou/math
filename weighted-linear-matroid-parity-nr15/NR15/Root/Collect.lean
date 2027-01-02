import NR15.Root.Sweep

/-! Duplicate-free collection from an arbitrary edge tape. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}

abbrev SetBox := Stack × Mem Bool
namespace SetBox

def first : SetBox := (Stack.zero,fun _ => false)
def good (b : SetBox) (V : Finset ℕ) := Stack.Lists b.1 V ∧ ∀ i, b.2 i = true ↔ i ∈ V

def add (b : SetBox) (k : ℕ) :=
  if b.2 k then b else (Stack.push b.1 k,store b.2 k true)

theorem init : good first ∅ := by simp [first,good,Stack.Lists,support,Stack.zero]

theorem record {b : SetBox} {V : Finset ℕ} (h : good b V) (k : ℕ) :
    good (add b k) (insert k V) := by
  by_cases s : b.2 k = true
  · simpa [add,s,insert_eq_of_mem ((h.2 _).mp s)] using h
  have p : k ∉ V := mt (h.2 _).mpr s
  rw [add,ite_eq_right s]
  refine ⟨⟨(support_push ..).trans (by rw [h.1.1]),by
    simp [Stack.push,h.1.2,card_insert_of_notMem p]⟩,?_⟩
  intro i
  by_cases u : i = k
  · simp [u]
  simp [store_other _ _ u,u,h.2]

def choose (f : Bool) (v : ℕ × ℕ) := if f then v.1 else v.2
def test (m : Mem Bool) (f : Bool) (v : ℕ × ℕ) := decide (m v.2 ≠ f)
def collect (m : Mem Bool) (f : Bool) (z : Spool) :=
  scan first (fun i b => if test m f (z.2 i) then add b (choose f (z.2 i)) else b)

theorem precise (m : Mem Bool) (f : Bool) (z : Spool) (n : ℕ) :
    good (collect m f z n) ((((range n).image z.2).filter
      fun v => test m f v = true).image (choose f)) := by
  induction n with
  | zero => simpa [collect,scan] using init
  | succ n ih =>
    rw [show collect m f z (n+1) = if test m f (z.2 n) then
      add (collect m f z n) (choose f (z.2 n)) else collect m f z n from rfl,
      range_add_one,image_insert,filter_insert]
    split
    · rw [image_insert]
      exact record ih _
    exact ih

def result (m : Mem Bool) (f : Bool) (z : Spool) := (collect m f z z.1).1

theorem occurs (m : Mem Bool) (f : Bool) (z : Spool) (j : ℕ) :
    j ∈ support (result m f z) ↔
      ∃ v ∈ z.ends, test m f v = true ∧ choose f v = j := by
  rw [result,(precise m f z z.1).1.1]
  simp only [mem_image,mem_filter,Spool.ends]
  grind

def Compute : Row (Mem Bool × Bool × Spool) Stack := fun x y t =>
  1 ≤ t ∧ (x.2.2.1:ℝ) ≤ t ∧ y = result x.1 x.2.1 x.2.2

theorem pay : Bill F Compute := by
  apply Bill.uniform
  intro I a b T h
  let f := fun z : ((Mem Bool × Bool × Spool) × ℕ) × SetBox =>
    if test z.1.1.1 z.1.1.2.1 (z.1.1.2.2.2 z.1.2)
      then add z.2 (choose z.1.1.2.1 (z.1.1.2.2.2 z.1.2)) else z.2
  exact (payScan (n:=fun x : Mem Bool × Bool × Spool => x.2.2.1)
    (by circuit) (s:=fun _ => first) (by circuit)
    (show Fixed F f by unfold f; circuit) (a:=a)
    (fun i => (h i).1) (fun i => (h i).2.1)).fst.congr (fun i => (h i).2.2.symm)

end SetBox
end NR15.Root.DNS.Layers
