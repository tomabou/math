import NR53.InterUpdate
import NR53.PlanPrice
import NR53.SwapPrice

/-! Fill the identity columns, update the chart, then reindex the rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Swap
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem paid_inter_plan (P : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (hs : 2 < s)
    (r p w : I → ℕ) (a' : I → Roster) (l : I → Plan) (Y : I → Grid F)
    (hb : ∀ i, 0 < (l i).1.1) (hr : ∀ i, (l i).1.1 ≤ r i)
    (le : ∀ i, interTime s (r i) (l i).1.1 (w i+r i) ≤ T i) :
    Paid F (fun i => (r i,p i,w i,a' i,l i,Y i))
      (fun i => applyPlan (r i) (p i) (w i) (a' i) (l i) (Y i)) T := by
  let A := ℕ × ℕ × ℕ × Roster × Plan × Grid F
  let u : I → A := fun i => (r i,p i,w i,a' i,l i,Y i)
  have pos := fun i => (hb i).trans_le (hr i)
  have width := fun i => (pos i).trans_le (Nat.le_add_left (r i) (w i))
  have bound (i : I) : (r i:ℝ)*(w i+r i:ℕ) ≤ T i := (inter_cover (pos i) hs.le).trans (le i)
  have h : Budget T := ((Budget.of_nat pos).mul (Budget.of_nat width)).grow bound
  have z := Fixed.var (F := F) (X := A)
  have d := z.snd.snd
  have t := d.snd.snd
  have wide := d.fst.inc z.fst
  have v := Fixed.var (F := F) (X := (A × ℕ) × ℕ)
  have b := v.fst.fst.snd.snd
  have i := v.fst.snd
  have j := v.snd
  have cell := Fixed.by_test (j.lt b.fst) ((b.snd.snd.snd.get i).get j)
    (Fixed.by_test (j.eq (b.fst.inc i)) (.lit 1) (.lit 0))
  have X := z.fst.payRect wide cell u h
    (fun k => box_le (pos k) (width k) le_rfl le_rfl (bound k))
  have inp := ((z.fst.pair (wide.pair t.fst.fst.fst)).paid u h).pair
    (X.pair ((t.fst.fst.snd.pair t.fst.snd.fst).paid u h))
  have raw := inp.seq ((Chart.paid_inter_update P hs r (fun i => w i+r i)
    (fun i => (l i).1.1) _ _ _ hb hr (fun _ => Nat.le_add_left _ _)).mono le)
  have g := Fixed.var (F := F) (X := A × Grid F)
  have e := Fixed.var (F := F) (X := ((A × Grid F) × ℕ) × ℕ)
  have f := e.fst.fst.fst.snd
  have key := fixed_axis f.fst f.snd.snd.fst e.fst.snd
  have k := f.snd.snd.snd.fst.snd.snd.get key
  exact ((Paid.input (a := u)).pair raw.snd).seq
    (g.fst.fst.payRect g.fst.snd.snd.fst ((e.fst.fst.snd.get k).get e.snd) _ h
      (fun i => box_le (pos i) (width i) le_rfl (Nat.le_add_right _ _) (bound i)))

/-! Compute both change lists before the rectangular update. -/
theorem paid_inter_data (P : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (hs : 2 < s)
    (x : I → Input F) (u v : I → Answer) (b : I → ℕ)
    (z : ∀ i, Passage (x i) (u i) (v i) (b i)) (hb : ∀ i, 0 < b i) :
    Paid F (fun i => (x i,u i,data (x i) (u i),v i)) (fun i => data (x i) (v i))
      (fun i => interTime s (x i).rows (b i) (spanSize (x i))) := by
  let r := fun i => (x i).rows
  let p := fun i => (x i).pairs
  let w := fun i => spanSize (x i)
  let n := fun i => w i + r i
  let T := fun i => interTime s (r i) (b i) (n i)
  have pos := fun i => (hb i).trans_le (bound (z i))
  have np (i : I) : 0 < n i := (pos i).trans_le (Nat.le_add_left _ _)
  have cover (i : I) : (r i:ℝ)*(n i:ℝ) ≤ T i := inter_cover (pos i) hs.le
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
    (paid_inter_plan P hs r p w a' l _ (fun i => by rw [lt];exact hb i)
      (fun i => by rw [lt];exact bound (z i)) (fun i => by rw [lt]))
  apply ((k.pair c).congr (fun i => (exact_update (z i)).1)).grow 2
  intro i
  have d : (n i:ℝ) ≤ 2*w i := by
    exact_mod_cast (show n i ≤ 2*w i by unfold n w spanSize r;omega)
  unfold T interTime wideTime
  change _ ≤ (↑(2:ℕ):ℝ)*((interUnits (r i) (b i))*((r i:ℝ)^(s-1)*w i))
  push_cast
  rw [mul_left_comm (2:ℝ),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity)) (by unfold interUnits; positivity)

end NR53.Ordinary.Swap
