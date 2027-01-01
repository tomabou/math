import FastLDMI.TimeSplit.Orientation

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}
/-!
# Thin slices of width b inside output slabs of width b²

Every output slab is formed from disjoint inner slices. Padding adds zeros.
-/

theorem rectangular (h : 0 < s) (L : Rect K n k) (R : Rect K k p) (i : Fin n) (j : Fin p) :
    ∑ g : Fin (blocks k s), ((chunk (s:=s) L g.val) * slice (b:=s) R g.val) i j = (L*R) i j := by
  simp only [Matrix.mul_apply]
  refine padded_sum h _ _ ?_ ?_
  · intro a
    rw [TimeSplit.selected h]
    simp [chunk,quotient,residue,Nat.div_add_mod,a.isLt]
  · intro x e
    simp [chunk,show ¬s*x.1.val+x.2.val < k from Nat.not_lt.mpr e]
def clips (b : ℕ) (d : MM.Bank) (X : Rect K n k) (Y : Rect K k s) :=
  tabulate (Bound.given (blocks k b)) fun a =>
    let u := cutCols b X a.val
    let v := cut b Y a.val
    let z := run d (Matrix.of u.value) (Matrix.of v.value)
    ⟨z.value,1+u.cost+1+v.cost+1+z.cost⟩

def clipTime (d : MM.Bank) (K : Type) [Field K] (n b s : ℕ) :=
  1 + cutColsTime n b + 1 + cutTime b s + 1 + time d K n b s

theorem clips_eq (b : ℕ) (g : d.Good) (X : Rect K n k) (Y : Rect K k s) :
    clips b d X Y = ⟨fun a => chunk (s:=b) X a.val * slice (b:=b) Y a.val,
      loopCost (blocks k b) (clipTime d K n b s)⟩ := by
  simp only [clips,cutCols_eq,cut_eq,run_eq g,tabulate_uniform]
  rfl

def sumClips (b : ℕ) (d : MM.Bank) (X : Rect K n k) (Y : Rect K k s) : Result (Mat K n s) :=
  let a := clips b d X Y
  let z := collapse a.value
  ⟨z.value,1+1+1+1+1+a.cost+1+z.cost⟩

def sumTime (d : MM.Bank) (K : Type) [Field K] (n k b s : ℕ) :=
  5 + loopCost (blocks k b) (clipTime d K n b s) + 1 +
    loopCost n (loopCost s (loopCost (blocks k b) 6))

theorem sumClips_eq (g : d.Good) (h : 0 < b) (X : Rect K n k) (Y : Rect K k s) :
    sumClips b d X Y = ⟨X*Y,sumTime d K n k b s⟩ := by
  simp only [sumClips,clips_eq b g,collapse,addUp_uniform,tabulate_uniform]
  congr 1
  ext i j
  rw [total_eq,rectangular h]

end Batched

end
end FastLDMI.Gliding
