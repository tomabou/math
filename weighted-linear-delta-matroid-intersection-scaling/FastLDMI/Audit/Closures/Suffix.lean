import FastLDMI.Audit.Closures.Interval
import FastLDMI.Odd.Group.Scans
import FastLDMI.Odd.Leaf
import FastLDMI.TimeSplit.Permutation
import FastLDMI.Material.Emit

/-! Counter traversals in the recursive parity and row-elimination subproblems. -/
namespace FastLDMI.Audit.Intervals
open MM MM.Schur
noncomputable section
variable {n p k : ℕ} {K : Type}

def first (D : Flags n) :=
  over (⟨none,1+1+1⟩ : Result (Option (Fin n)))
    (fun i y => ⟨if D i then some i else y,2+1+1+1⟩)

theorem first_ok (D : Flags n) :
    first D = Odd.Group.sample D (List.finRange n) := by
  apply realize
  · rfl
  intro i l
  rw [Odd.Group.sample]
  rfl

def largest (a : Fin n) (D : Flags n) :=
  over (⟨a,1+1+1⟩ : Result (Fin n))
    (fun i y => ⟨if D i && decide (y < i) then i else y,2+1+1+1+1⟩)

theorem largest_ok (a : Fin n) (D : Flags n) :
    largest a D = Odd.Group.highest a D (List.finRange n) := by
  apply realize
  · rfl
  intro i l
  rw [Odd.Group.highest]
  rfl

def absent (D : Flags (n+1)) :=
  over (⟨0,1+1+1⟩ : Result (Fin (n+1))) (fun i y => ⟨if D i then y else i,1+1+1+1⟩)

theorem absent_ok (D : Flags (n+1)) :
    absent D = Odd.missing D (List.finRange (n+1)) := by
  apply realize
  · rfl
  intro i l
  rw [Odd.missing]
  rfl

def sort (a : Fin p → Fin n) :=
  over (⟨[],1+1⟩ : Result (List (Fin p))) (fun i y =>
    let z := TimeSplit.placeIndex a i y
    ⟨z.value,1+z.cost⟩)

theorem sort_ok (a : Fin p → Fin n) :
    sort a = TimeSplit.sorting a (List.finRange p) := by
  apply realize
  · rfl
  intro i l
  rw [TimeSplit.sorting]
  simp only [Result.mk.injEq,true_and];omega

open TimeSplit Material
def fan (q : Fin k → Fin n) (X : Rect K k n) (tail : List (Event K n)) :=
  over (⟨tail,1+1⟩ : Result (List (Event K n))) (fun i y =>
    let h := tabulate (Bound.given n) fun _ => (⟨false,1⟩ : Result Bool)
    ⟨.fan ⟨q i,X i,h.value,true⟩::y,1+h.cost+2+2+1+4+1+1⟩)

theorem fan_ok (q : Fin k → Fin n) (X : Rect K k n) (tail : List (Event K n)) :
    fan q X tail = Material.emit q X tail (List.finRange k) := by
  apply realize
  · rfl
  intro i l
  rw [Material.emit]
  simp only [Result.mk.injEq,true_and];omega

end
end FastLDMI.Audit.Intervals
