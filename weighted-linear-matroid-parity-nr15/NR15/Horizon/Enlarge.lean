import NR15.Horizon.Rent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
def enlarged (d : Split) (m : ℕ) : Split :=
  (d.1+1,tab m (d.1+1) d.2)

theorem small_bar (r : j ≤ d.1) (m : ℕ) :
    bar (enlarged d m) j = bar d j := tab_in _ _ (Nat.lt_succ_of_le r)
theorem large_bar (r : d.1 < j) (m : ℕ) :
    bar (enlarged d m) j = m := tab_out _ _ r

theorem bounded (u₁ : Division b d) (v : extent b ≤ m) (i : ℕ) :
    bar (enlarged d m) i ≤ m := by
  rcases le_or_gt i d.1 with z|z
  · rw [small_bar z];exact (u₁.high z).trans v
  rw [large_bar z]

theorem grown (u₁ : Division b d) (v : extent b ≤ extent c) (e : sources c = sources b) :
    Division c (enlarged d (extent c)) := by
  refine ⟨(small_bar (Nat.zero_le _) _).trans (u₁.bottom.trans e.symm),
    large_bar (Nat.lt_succ_self _) _,?_⟩
  intro j l
  change j < d.1+1 at l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with h|h
  · subst j;rw [large_bar (Nat.lt_succ_self _)];exact bounded u₁ v _
  rw [small_bar h.le,small_bar (Nat.succ_le_of_lt h)]
  exact u₁.step _ h

theorem quick_enlarged :
    Quick F (fun v : Split × ℕ => v.1.1+1) (fun v => enlarged v.1 v.2) := by
  let n := fun v : Split × ℕ => v.1.1+1
  exact (Quick.fixed (F:=F) n (show Fixed F n by unfold n;circuit)).pair
    (tab_quick (n:=n) (z:=fun v => v.2) (f:=fun x => x.1.1.2 x.2)
      (by unfold n;circuit) (by circuit) (by circuit))

abbrev Extra (F X : Type) := (X × ℕ) × Mem ℕ × Mem (WP.Vector F)
def combine (s : Sensor F X) : Sensor F (Extra F X) where
  value := fun x j k => if j < x.1.2 then s.value x.1.1 j k else WP.vec (x.2.2 (seed x.2.1 j)) k
  width := fun x => s.width x.1.1
  cell := by
    let Z := Extra F X × ℕ × ℕ
    let n := fun x : Z => s.width x.1.1.1
    have z := Quick.fixed (F:=F) n Fixed.var
    have v := z.thenFixed (g:=fun x => (x.1.1.1,x.2)) (by unfold Z;circuit)
    have l := v.after s.cell (fun _ => le_rfl)
    exact (z.pair l).thenFixed (g:=fun x =>
      if x.1.2.1 < x.1.1.1.2 then x.2 else WP.vec (x.1.1.2.2 (seed x.1.1.2.1 x.1.2.1)) x.1.2.2)
      (by unfold Z;circuit)
end Horizon

end NR15.Gate
