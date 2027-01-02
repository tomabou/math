import NR15.Rim.Drive
import NR53.LabelCode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}


abbrev Directory := (Ids × Mem ℕ) × Mem Bool

def build (g : Mem Bool) (n : ℕ) : Directory :=
  let p := enumerate g n
  ((p,Refine.last p.2 p.1),g)

def count (d : Directory) := d.1.1.1
def row (d : Directory) := d.1.1.2
def whereIs (d : Directory) := d.1.2
def mask (d : Directory) := d.2

def Size (g : Mem Bool) (n : ℕ) := #((range n).filter (fun i => g i))

structure Runs (d : Directory) (n : ℕ) : Prop where
  valid : ∀ i < count d, row d i < n ∧ mask d (row d i)
  left : ∀ i < count d, whereIs d (row d i) = i
  right : ∀ i < n, mask d i → whereIs d i < count d ∧ row d (whereIs d i) = i

theorem built (g : Mem Bool) (n : ℕ) : Runs (build g n) n := by
  have w := enumerate_spec g n
  refine ⟨w.valid,?_,?_⟩
  · intro i e
    obtain ⟨l,r⟩ := Refine.last_mem (enumerate g n).2 (n:=(enumerate g n).1) e
    exact w.inject _ l _ e r
  intro i e t
  obtain ⟨j,v,rfl⟩ := w.all _ e t
  exact Refine.last_mem _ v

variable {d : Directory}

theorem Runs.size (y : Runs d n) : count d = Size (mask d) n := by
  rw [Size,← card_range (count d)]
  refine card_bij' (fun i _ => row d i) (fun j _ => whereIs d j) ?_ ?_ ?_ ?_
  · intro i e
    have u := y.valid _ (mem_range.mp e)
    exact mem_filter.mpr ⟨mem_range.mpr u.1,u.2⟩
  · intro j e
    have m := mem_filter.mp e
    exact mem_range.mpr (y.right _ (mem_range.mp m.1) m.2).1
  · intro i e
    exact y.left _ (mem_range.mp e)
  intro j e
  have m := mem_filter.mp e
  exact (y.right _ (mem_range.mp m.1) m.2).2

theorem Runs.bound (y : Runs d n) : count d ≤ n :=
  y.size.trans_le ((card_filter_le ..).trans_eq (card_range _))


end NR15.Compact
