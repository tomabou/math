import NR53.PageLines
import NR53.PackRecords

/-! Write two rectangles with implicit zero heavy corner. Matrix entries in the original grid have physical addresses, including the fixed source at the end. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
namespace Board
variable (x : Board)
def span (b : Bool) := x.start b + (x.slice true b).1
def localValue (g : Grid F) (i j : ℕ) := g (x.oldAt true i) (x.oldAt false j)

def display (g : Grid F) : Grid F :=
  let top := rectangle (x.start true) (x.span false) (x.localValue g)
  let low := rectangle (x.slice true true).1 (x.start false)
    (fun i => x.localValue g (x.start true+i))
  tab (fun _ => 0) (x.span true) fun i =>
    if i < x.start true then top i else low (i-x.start true)

def panel (g : Grid F) (u : Bool) : Heavy F :=
  (((x.slice true true).1,(x.slice true false).1),(x.start true,x.start false),
    ((x.strip false).1,x.hubs.1,x.pure.1),
    x.display g,x.sharedData x.ids,x.pureData x.ids,fun _ => (u,1))

theorem outside {i j : ℕ} (a : x.start true ≤ i) (b : x.start false ≤ j) :
    x.display g i j = 0 := by
  unfold display
  by_cases h : i < x.span true
  · rw [tab_in _ _ h,ite_eq_right (Nat.not_lt.mpr a),rectangle,
      tab_in _ _ (by unfold span at h;omega : i-x.start true < (x.slice true true).1),
      tab_out _ _ b]
  exact congrFun (tab_out _ _ (le_of_not_gt h)) _

theorem inside {i j : ℕ} (a : i < x.span true) (b : j < x.span false)
    (p : i < x.start true ∨ j < x.start false) :
    x.display g i j = x.localValue g i j := by
  rw [display,tab_in _ _ a]
  split
  · exact rectangle_in _ ‹_› b
  · have e : i-x.start true < (x.slice true true).1 := by unfold span at a;omega
    rw [rectangle_in _ e (by omega : j < x.start false)]
    rw [Nat.add_sub_of_le (by omega)]

theorem void (g : Grid F) (u : Bool) : ∀ i < (x.panel g u).a, ∀ j < (x.panel g u).b,
    (x.panel g u).data ((x.panel g u).c+i) ((x.panel g u).d+j) = 0 :=
  fun i _ j _ => x.outside (Nat.le_add_right _ i) (Nat.le_add_right _ j)

end Board

end NR53.Packing
