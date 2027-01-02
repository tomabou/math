import NR15.WP.Watch
import NR15.Run.Iterate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

/-- Arbitrary scalar reader for the actual epoch table. Its work has
to be paid for the column and row supplied at runtime. -/
structure Sensor (F X : Type) [Field F] [DecidableEq F] where
  value : X → Columns F
  width : X → ℕ
  cell : Quick F (fun x : X × ℕ × ℕ => width x.1)
    (fun x => value x.1 x.2.1 x.2.2)

variable (a₀ : Sensor F X)

theorem Sensor.locate : Quick F (fun x : X × Ref F × ℕ => a₀.width x.1)
    (fun x => readAt (a₀.value x.1) x.2.1 x.2.2) := by
  let d := fun x : X × Ref F × ℕ => a₀.width x.1
  have u := Quick.fixed (F:=F) d (Fixed.var (X:=X × Ref F × ℕ))
  let g := fun x : X × Ref F × ℕ => (x.1,x.2.1.1.2,x.2.2)
  have r := (Quick.fixed d (show Fixed F g by unfold g; circuit)).seq a₀.cell (fun _ => rfl)
  let t := fun p : (X × Ref F × ℕ) × F =>
    if p.1.2.2 < p.1.2.1.2.1 then
      if p.1.2.1.1.1 then p.2 else p.1.2.1.2.2 p.1.2.2 else 0
  exact (u.pair r).thenFixed (show Fixed F t by unfold t; circuit)

abbrev Lab (F X : Type) := (ℕ × Heap) × (ℕ × Mem Bool) × X × Flags F
abbrev Tick (F X : Type) := (Lab F X × ℕ) × Paint F
def row (x : Tick F X) : ℕ := x.1.1.2.1.1-(x.1.2+1)
def number (x : Tick F X) : ℕ :=
  Heap.label x.1.1.1.1 x.1.1.1.2 (row x)

def inspect (p : Tick F X) :=
  let w := readAt (a₀.value p.1.1.2.2.1) (p.2.1 (number p)) (row p)
  let m := p.1.1.2.2.2
  tint (row p) (number p) (decide (m.1.2 (number p) < m.2 (row p)))
    (p.1.1.2.1.2 (row p) && decide (w ≠ 0)) p.2

def price (a : Lab F X) := a.1.1 + a₀.width a.2.2.1

theorem quick_inspect : Quick F (fun p : Tick F X => price a₀ p.1.1) (inspect a₀) := by
  let d (p : Tick F X) := price a₀ p.1.1
  have n : Quick F (fun p : Tick F X => p.1.1.1.1) number := by
    unfold number row Heap.label; quick
  have h := (Quick.fixed (F:=F) d Fixed.var).pair
    (n.enlarge (fun _ => Nat.le_add_right _ _))
  let g := fun x : Tick F X × ℕ => (x.1.1.1.2.2.1,x.1.2.1 x.2,row x.1)
  have y := (h.thenFixed (show Fixed F g by unfold g; circuit)).after a₀.locate
    (fun _ => Nat.le_add_left _ _)
  let step := fun x : (Tick F X × ℕ) × F =>
    let p := x.1.1
    let m := p.1.1.2.2.2
    tint (row p) x.1.2 (decide (m.1.2 x.1.2 < m.2 (row p)))
      (p.1.1.2.1.2 (row p) && decide (x.2 ≠ 0)) p.2
  exact (h.pair y).thenFixed (show Fixed F step by unfold step; circuit)

def watchLab (x : Lab F X) := watch (a₀.value x.2.2.1) (Heap.label x.1.1 x.1.2)
  x.2.1.2 x.2.2.2 x.2.1.1

theorem quick_watch : Quick F (fun x : Lab F X => x.2.1.1*(price a₀ x+1))
    (fun x => watchLab a₀ x x.2.1.1) := by
  refine Quick.loop (s:=watchLab a₀) (n:=fun x => x.2.1.1) (d:=price a₀)
    (by circuit) (Quick.fixed _ ?_) (quick_inspect a₀) (fun x i _ => ?_) (fun _ => le_rfl)
  · simp only [watchLab,watch];circuit
  rw [watchLab,watch];rfl

end Atlas
end NR15.WP
