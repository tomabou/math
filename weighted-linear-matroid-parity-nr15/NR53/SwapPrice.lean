import NR53.AdvanceChart
import NR53.PlanPrice

/-! The price of changing coordinates from one completed solution to
another. The caller supplies the old array, not the two change lists. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Swap
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem paid_data (P : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (Q : ProductSpec F s Thin) (hs : 2 ≤ s)
    (x : I → Input F) (u v : I → Answer) (b : I → ℕ)
    (z : ∀ i, Passage (x i) (u i) (v i) (b i)) (hb : ∀ i, 0 < b i) :
    Paid F (fun i => (x i,u i,data (x i) (u i),v i)) (fun i => data (x i) (v i))
      (fun i => narrowTime s (x i).rows (b i) (spanSize (x i))) := by
  let r := fun i => (x i).rows
  let p := fun i => (x i).pairs
  let w := fun i => spanSize (x i)
  let n := fun i => w i + r i
  let T := fun i => narrowTime s (r i) (b i) (n i)
  have pos := fun i => (hb i).trans_le (bound (z i))
  have np (i : I) : 0 < n i := (pos i).trans_le (Nat.le_add_left _ _)
  have cover (i : I) : (r i:ℝ)*(n i:ℝ) ≤ T i := narrow_cover (pos i) hs
  have h : Budget T := ((Budget.of_nat pos).mul (Budget.of_nat np)).grow cover
  have rm (i : I) := (box_le (pos i) (np i) le_rfl le_rfl (cover i)).1
  have pm (i : I) : (p i:ℝ) ≤ T i :=
    (box_le (pos i) (np i) le_rfl (show p i ≤ n i by unfold n w p spanSize;omega) (cover i)).2.1
  let a := fun i => roster (x i,u i)
  let a' := fun i => roster (x i,v i)
  let l := fun i => addresses (r i) (p i) (a i) (a' i) (u i) (v i)
  have lt (i : I) : (l i).1.1 = b i := (exact_update (z i)).2.1
  have t := Paid.input (F := F) (T := T) (a := fun i => (x i,u i,data (x i) (u i),v i))
  have y := t.snd.snd
  have k := (t.fst.pair y.snd).seq (paid_roster _ h rm pm)
  have f := t.fst.fst
  have N := f.thenFixed (show Fixed F (fun t : ℕ × ℕ => t.1+2*t.2) from
    (Fixed.var.fst.inc ((Fixed.num 2).times Fixed.var.snd))) h
  have bm := fun i => (Nat.cast_le.mpr (bound (z i))).trans (rm i)
  have m := (f.fst.pair (f.snd.pair (y.fst.fst.pair (k.pair (t.snd.fst.pair y.snd))))).seq
    (paid_addresses r p a a' u v h rm
      (fun i => by rw [(exact_update (z i)).2.1];exact bm i)
      (fun i => by rw [(exact_update (z i)).2.2];exact bm i))
  have c := (f.fst.pair (f.snd.pair (N.pair (k.pair (m.pair y.fst.snd))))).seq
    (paid_plan P Q hs r p w a' l _ (fun i => by rw [lt];exact hb i)
      (fun i => by rw [lt];exact bound (z i)) (fun i => by rw [lt]))
  apply ((k.pair c).congr (fun i => (exact_update (z i)).1)).grow 2
  intro i
  have d : (n i:ℝ) ≤ 2*w i := by
    exact_mod_cast (show n i ≤ 2*w i by unfold n w spanSize r;omega)
  unfold T narrowTime wideTime
  change _ ≤ (↑(2:ℕ):ℝ)*((1+(b i:ℝ)/Real.sqrt (r i))*((r i:ℝ)^(s-1)*w i))
  push_cast
  rw [mul_left_comm (2:ℝ),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity)) (by positivity)

end NR53.Ordinary.Swap
