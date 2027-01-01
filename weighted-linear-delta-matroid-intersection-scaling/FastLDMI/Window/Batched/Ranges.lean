import FastLDMI.Window.Batched.Inner

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}
def sparse (b : ℕ) (d : MM.Bank) (s : ℕ) (X : Rect K n k) (Y : Rect K k p) (f : Fin r → Fin k) (g : ℕ) : Result (Mat K n s) :=
  let x := cols X f
  let y := rows s Y f g
  let z := sumClips b d (Matrix.of x.value) (Matrix.of y.value)
  ⟨z.value,1+x.cost+1+y.cost+1+z.cost⟩

def sparseCost (d : MM.Bank) (K : Type) [Field K] (b n r s : ℕ) :=
  1 + loopCost n (loopCost r 6) + 1 + loopCost r (loopCost s 12) + 1 + sumTime d K n r b s

theorem sparse_eq (g : d.Good) (h : 0 < s) (h₀ : 0 < b) (X : Rect K n k) (Y : Rect K k p)
    (f : Fin r → Fin k) (j : ℕ) :
    sparse b d s X Y f j =
      ⟨pickCols X f * pickRows (s:=s) Y f j,sparseCost d K b n r s⟩ := by
  simp only [sparse,cols,rows,tabulate_uniform,sumClips_eq g h₀]
  rfl
def patch (b : ℕ) (d : MM.Bank) (s : ℕ) (Z : Zones k p)
    (X : Rect K n k) (Y : Rect K k p) (g : ℕ) : Result (Mat K n s) :=
  let z := scan Z s g
  let u := compact z.value
  let r := sparse b d s X Y u.value.index g
  ⟨r.value,1+1+1+z.cost+1+u.cost+1+1+r.cost⟩

def patchCost (d : MM.Bank) (K : Type) [Field K] (b s n : ℕ) (Z : Zones k p) (g : ℕ) :=
  3 + scanCost k s + 1 + (compact (touch Z s g)).cost + 1 + 1 +
    sparseCost d K b n (touched Z s g).card s

theorem patch_cost (g : d.Good) (h : 0 < s) (h₀ : 0 < b)
    (X : Rect K n k) (Y : Rect K k p) (j : ℕ) :
    (patch b d s Z X Y j).cost = patchCost d K b s n Z j := by
  simp only [patch,scan_eq,sparse_eq g h h₀,patchCost,touched,(compact_chosen _).card]

theorem patch_cell (g : d.Good) (h : 0 < s) (h₀ : 0 < b)
    (X : Rect K n k) (Y : Rect K k p) (a : Zones.Support Z Y) (i : Fin n) (j : Fin p) :
    (patch b d s Z X Y (quotient s j).val).value i (residue h j) = (X*Y) i j := by
  unfold patch
  rw [scan_eq]
  dsimp only
  rw [sparse_eq g h h₀]
  exact compressed_entry a X h (j:=j) (compact_chosen (touch Z s (quotient s j).val)) i

def restrictedRun (b : ℕ) (d : MM.Bank) (h : 0 < s) (Z : Zones k p)
    (X : Rect K n k) (Y : Rect K k p) : Result (Mat K n p) :=
  let a := tabulate (Bound.given (blocks p s)) fun g => patch b d s Z X Y g.val
  let z := tabulate (Bound.given n) fun i => tabulate (Bound.given p) fun j =>
    ⟨a.value (quotient s j) i (residue h j),1+1+1+1+1+1+1+1⟩
  ⟨z.value,1+1+1+1+a.cost+1+z.cost⟩

def restrictedRunCost (d : MM.Bank) (K : Type) [Field K] (b s n : ℕ) (Z : Zones k p) :=
  4 + totalCost (fun g : Fin (blocks p s) => patchCost d K b s n Z g.val)
    + 1 + loopCost n (loopCost p 8)

theorem restrictedRun_eq (g : d.Good) (h : 0 < s) (h₀ : 0 < b) (X : Rect K n k) (Y : Rect K k p)
    (a : Zones.Support Z Y) :
    restrictedRun b d h Z X Y = ⟨X*Y,restrictedRunCost d K b s n Z⟩ := by
  simp only [restrictedRun,tabulate_uniform]
  rw [tabulate_actual]
  simp only [patch_cost g h h₀,patch_cell g h h₀ X Y a]
  rfl

end Batched

end
end FastLDMI.Gliding
