import FastLDMI.Audit.Closures.Interval
import FastLDMI.Blocking.Refresh

/-!
# The first-hit scan and the saved cursor

A single offset, with the row count as sentinel, implements each
remaining suffix. Success stops immediately. A miss increments the
offset. There is no construction of the suffix, including at entry.
-/
namespace FastLDMI.Audit.Intervals
open MM Blocking.Root
variable {K A : Type} [Field K] [DecidableEq K] {m n : ℕ}

abbrev Offset (m : ℕ) := Fin (m+1)

def left (i : Offset m) := span m (m-i.val) i.val (by omega)

theorem left_zero : left (0 : Offset m) = List.finRange m := by
  simpa only [left,Fin.val_zero,Nat.sub_zero] using all m

def after (i : Offset m) (h : i.val < m) : Offset m := ⟨i.val+1,by omega⟩

theorem left_ok (i : Offset m) (h : i.val < m) :
    left i = ⟨i.val,h⟩ :: left (after i h) := by
  let j := m-(i.val+1)
  have e : m-i.val = j+1 := by unfold j;omega
  unfold left
  simp only [e]
  exact succ _

theorem left_nil (i : Offset m) (h : ¬i.val < m) : left i = [] := by
  have e : m-i.val = 0 := by omega
  simp only [left,e];rfl

def head (i : Offset m) : Option (Fin m) :=
  if h : i.val < m then some ⟨i.val,h⟩ else none

theorem head_ok (i : Offset m) : head i = (left i).head? := by
  by_cases h : i.val < m
  · rw [head,dif_pos h,left_ok i h]; rfl
  rw [head,dif_neg h,left_nil i h]; rfl

def seek (p : Term K (A × Fin m) Bool) (a : A) (i : Offset m) : Result (Offset m) :=
  if h : i.val < m then
    let y := p.run (a,⟨i.val,h⟩)
    if y.value then ⟨i,1+1+2+y.cost+1+1⟩
    else
      let z := seek p a (after i h)
      ⟨z.value,1+1+2+y.cost+1+1+1+z.cost⟩
  else ⟨i,1+1⟩
termination_by m-i.val
decreasing_by unfold after;simp only;omega

def expose (z : Result (Offset m)) : Result (List (Fin m)) := ⟨left z.value,z.cost⟩

theorem seek_ok (p : Term K (A × Fin m) Bool) (a : A) (i : Offset m) :
    expose (seek p a i) = p.scan a (left i) := by
  rw [seek]
  by_cases h : i.val < m
  · rw [dif_pos h,left_ok i h,Term.scan]
    dsimp only
    split
    · simp only [expose,left_ok i h]
    rw [← seek_ok p a (after i h)]
    rfl
  rw [dif_neg h,left_nil i h,Term.scan]
  simp only [expose,left_nil i h]
termination_by m-i.val
decreasing_by unfold after;simp only;omega

def find (p : Term K (A × Fin m) Bool) (a : A) : Result (Option (Fin m)) :=
  let y := seek p a 0
  ⟨head y.value,y.cost+1+1+1⟩

theorem find_ok (p : Term K (A × Fin m) Bool) (a : A) :
    find p a = p.find a (List.finRange m) := by
  rw [find,Term.find,← left_zero,← seek_ok,head_ok]
  rfl

end FastLDMI.Audit.Intervals
