import FastLDMI.TimeSplit.Compress

/-!
# Executing the supported product

Uniform panel bounds would lose the sparsity saving. The charged
loop below retains every individual panel time.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ} {Z : Zones k p}

theorem visit_sum (f : Fin p → ℕ) (xs : List (Fin p)) :
    visits f xs = 1 + (xs.map (fun i => f i + 3)).sum := by
  induction xs with
  | nil => simp [visits]
  | cons i xs ih => simp only [visits,ih,List.map_cons,List.sum_cons]; omega

def totalCost (f : Fin p → ℕ) := 3 + ∑ i, (f i + 3)

theorem tabulate_actual {B : Type} (f : Fin p → Result B) :
    tabulate (Bound.given p) f =
      ⟨fun i => (f i).value,totalCost (fun i => (f i).cost)⟩ := by
  have hr : (List.finRange p).toFinset = univ := by ext; simp
  simp only [tabulate,vec_get,visit_sum,totalCost,← hr,
    List.sum_toFinset _ (List.nodup_finRange p),← Nat.add_assoc]

def process (d : Bank) (s : ℕ) (Z : Zones k p)
    (X : Rect K n k) (Y : Rect K k p) (g : ℕ) : Result (Mat K n s) :=
  let z := scan Z s g
  let u := compact z.value
  let r := packed d s X Y u.value.index g
  ⟨r.value,1+1+1+z.cost+1+u.cost+1+1+r.cost⟩

def processCost (d : Bank) (K : Type) [Field K] (s n : ℕ) (Z : Zones k p) (g : ℕ) :=
  3 + scanCost k s + 1 + (compact (touch Z s g)).cost + 1 + 1 +
    packedCost d K n (touched Z s g).card s

theorem process_cost (g : d.Good) (h : 0 < s)
    (X : Rect K n k) (Y : Rect K k p) (j : ℕ) :
    (process d s Z X Y j).cost = processCost d K s n Z j := by
  simp only [process,scan_eq,packed_eq g h,processCost,touched,(compact_chosen _).card]

theorem process_cell (g : d.Good) (h : 0 < s)
    (X : Rect K n k) (Y : Rect K k p) (a : Zones.Support Z Y) (i : Fin n) (j : Fin p) :
    (process d s Z X Y (quotient s j).val).value i (residue h j) = (X*Y) i j := by
  unfold process
  rw [scan_eq]
  dsimp only
  rw [packed_eq g h]
  exact compressed_entry a X h (j:=j) (compact_chosen (touch Z s (quotient s j).val)) i

def restricted (d : Bank) (h : 0 < s) (Z : Zones k p)
    (X : Rect K n k) (Y : Rect K k p) : Result (Mat K n p) :=
  let a := tabulate (Bound.given (blocks p s)) fun g => process d s Z X Y g.val
  let z := tabulate (Bound.given n) fun i => tabulate (Bound.given p) fun j =>
    ⟨a.value (quotient s j) i (residue h j),1+1+1+1+1+1+1+1⟩
  ⟨z.value,1+1+1+1+a.cost+1+z.cost⟩

def restrictedCost (d : Bank) (K : Type) [Field K] (s n : ℕ) (Z : Zones k p) :=
  4 + totalCost (fun g : Fin (blocks p s) => processCost d K s n Z g.val)
    + 1 + loopCost n (loopCost p 8)

theorem restricted_eq (g : d.Good) (h : 0 < s) (X : Rect K n k) (Y : Rect K k p)
    (a : Zones.Support Z Y) :
    restricted d h Z X Y = ⟨X*Y,restrictedCost d K s n Z⟩ := by
  simp only [restricted,tabulate_uniform]
  rw [tabulate_actual]
  simp only [process_cost g h,process_cell g h X Y a]
  rfl

end
end FastLDMI.TimeSplit
