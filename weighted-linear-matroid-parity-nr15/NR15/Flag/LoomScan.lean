import NR15.Flag.LoomDrop

/-! Source equality checks and enumeration of the selected stages.
Every comparison reads a constant number of scalar cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

abbrev Instance (F : Type) := Board F × Span × ℕ × ℕ
def check (a : Instance F) := test a.1 a.2.2.1 a.2.2.2 a.2.1 a.2.1.1

theorem paid_check {a : ι → Instance F}
    (b : Budget T) (h : ∀ i, ((a i).2.1.1:ℝ) ≤ T i) : Paid F a (check ∘ a) T := by
  let f := fun y : (Instance F × ℕ) × Bool =>
    let j := y.1.1.2.1.1 * y.1.1.2.1.2 + y.1.2
    y.2 && decide (j < rows y.1.1.1) &&
      decide ((op y.1.1.1 y.1.1.2.2.1 j).1 = y.1.1.2.2.2)
  exact Fixed.var.snd.fst.fst.payScan (Fixed.bit true)
    (show Fixed F f by unfold f; circuit) a b h

theorem paid_use {a : ι → Group F × ℕ}
    (b : Budget T) (h : ∀ i, (2:ℝ)*width (a i).1 ≤ T i) :
    Paid F a (fun i => use (a i).1 (a i).2) T := by
  let p := fun z : Group F × ℕ => (z.1.1,z.1.2,z.2,base z.1 z.2)
  let q := fun z : Group F × ℕ => (z.1.1,larger z.1.2,z.2,base z.1 z.2)
  have x := (show Fixed F p by unfold p; circuit).paid a b
  have y := (show Fixed F q by unfold q; circuit).paid a b
  have l := x.seq (paid_check b (fun i => by
    change (width (a i).1:ℝ) ≤ _
    linarith [h i,Nat.cast_nonneg (α:=ℝ) (width (a i).1)]))
  have r := y.seq (paid_check b (fun i => by simpa [q,larger,width] using h i))
  exact (l.pair r).thenFixed (show Fixed F (fun v : Bool × Bool => v.1 && !v.2) by circuit) b

def scanCost (y : Group F) : ℝ := ((steps y.1:ℝ)+1)*(2*width y+1)
theorem scan_one (y : Group F) : 1 ≤ scanCost y :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

end NR15.Flag.Loom
