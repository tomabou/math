import NR15.Flag.LoomRate
import NR15.Flag.LoomProduct
import NR53.SumTab

/-! All the disjoint target blocks at a given width. No work
indexed by the source range is spent when a block is empty. -/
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

def amount (δ : ℝ) (x : Board F) :=
  ((rows x:ℝ) + 2 * intervals x + 1) * unit δ x

theorem amount_one (e : 0 < δ) (x : Board F) : 1 ≤ amount δ x :=
  one_le_mul_of_one_le_of_one_le (by simp; positivity) (unit_one e x)

theorem level_bound (e : 0 < δ) (d : 0 < w) (x : Board F) :
    ∑ k ∈ range (tiles x w), cost δ (x,w,k) ≤ amount δ x := by
  have q := zero_le_one.trans (unit_one e x)
  apply le_trans (sum_le_sum fun k _ => per_group (y:=(x,w,k)) e d)
  dsimp only [width]
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ q
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply add_le_add
  · exact_mod_cast Nat.div_mul_le_self (rows x) w
  exact_mod_cast density d x

def layer (x : Board F) (w : ℕ) :=
  tab (Formula.zeroGrid F) (tiles x w) fun k => group (x,w,k)

theorem paid_layer (e : 0 < δ) (z : ι → Board F × ℕ) (d : ∀ i, 0 < (z i).2) :
    Paid F z (fun i => layer (z i).1 (z i).2) (fun i => amount δ (z i).1) := by
  let n := fun i => tiles (z i).1 (z i).2
  let U := fun i k => cost δ ((z i).1,(z i).2,k)
  have h : Budget (fun i => amount δ (z i).1) := fun _ => amount_one e _
  refine Paid.sumTab (n:=n) (U:=U) (f:=fun i k => group ((z i).1,(z i).2,k))
    h (fun _ _ _ => floor ..) 1 (fun i => by simpa using level_bound e (d i) (z i).1)
    ((Fixed.var.fst.fst.fst.quot Fixed.var.snd).paid z h)
    ((Fixed.lit 0).empty.empty.paid z h) ?_
  exact ((show Fixed F (fun t : (Board F × ℕ) × ℕ => (t.1.1,t.1.2,t.2)) by circuit).paid _
    (fun _ => floor ..)).seq (paid_group e _)

end NR15.Flag.Loom
