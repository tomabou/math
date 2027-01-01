import FastLDMI.TimeSplit.Touches

/-!
# A panel after deleting untouched inner indices
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ} {Z : Zones k p}

def pickCols (X : Rect K n k) (f : Fin r → Fin k) : Rect K n r :=
  Matrix.of (fun i j => X i (f j))

def pickRows (Y : Rect K k p) (f : Fin r → Fin k) (g : ℕ) : Rect K r s :=
  Matrix.of (fun i j => if h : s*g+j.val < p then Y (f i) ⟨s*g+j.val,h⟩ else 0)

theorem compressed_entry {Y : Rect K k p} (a : Zones.Support Z Y) (X : Rect K n k)
    (h : 0 < s) {j : Fin p} {f : Fin r → Fin k}
    (c : Chosen (touch Z s (quotient s j).val) f) (i : Fin n) :
    (pickCols X f * pickRows (s:=s) Y f (quotient s j).val) i (residue h j) = (X*Y) i j := by
  have eq : ∀ t, pickRows (s:=s) Y f (quotient s j).val t (residue h j) = Y (f t) j := by
    intro t
    simp [pickRows,residue,quotient,Nat.div_add_mod,j.isLt]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let w := touched Z s (quotient s j).val
  have inactive (b : Fin k) (_ : b ∈ univ) (g : b ∉ w) : X i b * Y b j = 0 := by
    have z : Y b j = 0 := by
      by_contra o
      apply g
      have hw := a b j o
      refine hit_iff.mpr ⟨residue h j,?_,?_⟩ <;> simp [residue,quotient,Nat.div_add_mod,j.isLt,hw]
    rw [z,mul_zero]
  rw [← sum_subset (subset_univ w) inactive]
  refine sum_bij (fun t _ => f t) (fun t _ => (c.range _).mpr ⟨t,rfl⟩)
    (fun _ _ _ _ e => c.injective e) ?_ ?_
  · intro u q
    obtain ⟨t,e⟩ := (c.range u).mp q
    exact ⟨t,mem_univ _,e⟩
  · intro u _
    rw [eq]; rfl

def cols (X : Rect K n k) (f : Fin r → Fin k) :=
  tabulate (Bound.given n) fun i => tabulate (Bound.given r) fun j =>
    ⟨X i (f j),1+1+1+1+1+1⟩

def rows (s : ℕ) (Y : Rect K k p) (f : Fin r → Fin k) (g : ℕ) :=
  tabulate (Bound.given r) fun i => tabulate (Bound.given s) fun j =>
    ⟨if h : s*g+j.val < p then Y (f i) ⟨s*g+j.val,h⟩ else 0,
      1+1+1+1+1+1+1+1+1+1+1+1⟩

def packed (d : Bank) (s : ℕ) (X : Rect K n k) (Y : Rect K k p) (f : Fin r → Fin k) (g : ℕ) : Result (Mat K n s) :=
  let x := cols X f
  let y := rows s Y f g
  let z := panel d (Matrix.of x.value) (Matrix.of y.value)
  ⟨z.value,1+x.cost+1+y.cost+1+z.cost⟩

def packedCost (d : Bank) (K : Type) [Field K] (n r s : ℕ) :=
  1 + loopCost n (loopCost r 6) + 1 + loopCost r (loopCost s 12) + 1 + panelCost d K n r s

theorem packed_eq (g : d.Good) (h : 0 < s) (X : Rect K n k) (Y : Rect K k p)
    (f : Fin r → Fin k) (j : ℕ) :
    packed d s X Y f j =
      ⟨pickCols X f * pickRows (s:=s) Y f j,packedCost d K n r s⟩ := by
  simp only [packed,cols,rows,tabulate_uniform,panel_eq g h]
  rfl

end
end FastLDMI.TimeSplit
