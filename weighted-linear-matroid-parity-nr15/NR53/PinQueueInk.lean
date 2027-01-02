import NR53.PinQueueShadow

/-! Sampling any coefficient of a merged row uses only the two end depths and the original stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
open Front.Pile
variable {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}
open Branched
variable {b c y : Replace.Packet F} {e : ℕ}

def duration (v : View F) (j e : ℕ) :=
  total (pile v j) - total (sliceAt (pile v j) (e - v.2.1))

def stamp (v : View F) (j e : ℕ) (m : Mem Bool) : Replace.Directive :=
  let l := duration v j e
  (j,(fun _ => 0),price v j-l,l,m)

def ink (v : View F) (j e : ℕ) (m : Mem Bool) (i : ℕ) :=
  if decide (i < v.1.1) && m i then
    factor (pile v i) - factor (sliceAt (pile v i) (e-v.2.1)) + (if decide (i = j) then 1 else 0)
  else 0

theorem has_pile (g : Good n z) (t : band z i = true) : i ∈ live n z := by
  obtain ⟨l,a,_⟩ := grid_live.mp ((band_live (d:=0) g).mp t)
  exact on_list.mpr ⟨l,a⟩

theorem stamp_eq (u : Shadow n z v) (g : Good n z) (a : pending z = true) :
    stamp v (pivot z) (v.2.1+q) (band z) = (merged z q).1 := by
  have h := has_pile g (g.focus a).self
  simp only [stamp,duration,merged,Rapid.distance,u.cost h,u.stack _ h,Nat.add_sub_cancel_left]

theorem ink_eq (u : Shadow n z v) (g : Good n z) (i : ℕ) :
    ink v (pivot z) (v.2.1+q) (band z) i = (merged z q).2 i := by
  by_cases h : i < n
  · by_cases t : band z i = true
    · simp [ink,merged,g.size,u.count,h,t,u.stack _ (has_pile g t)]
    simp [ink,merged,g.size,u.count,h,t]
  simp [ink,merged,g.size,u.count,h,tab_out _ _ (not_lt.mp h)]

end NR53.Phys.Reader.Collect.Splitter
