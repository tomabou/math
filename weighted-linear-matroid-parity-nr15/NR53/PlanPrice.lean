import NR53.AddressPrice
import NR53.SwapResult

/-! Composite cost for applying the two lists. Both the new order
and attached padding are materialized by charged rectangles. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Swap
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem paid_plan (P : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (Q : ProductSpec F s Thin) (hs : 2 ≤ s)
    (r p w : I → ℕ) (a' : I → Roster) (l : I → Plan) (Y : I → Grid F)
    (hb : ∀ i, 0 < (l i).1.1) (hr : ∀ i, (l i).1.1 ≤ r i)
    (le : ∀ i, narrowTime s (r i) (l i).1.1 (w i+r i) ≤ T i) :
    Paid F (fun i => (r i,p i,w i,a' i,l i,Y i))
      (fun i => applyPlan (r i) (p i) (w i) (a' i) (l i) (Y i)) T := by
  let A := ℕ × ℕ × ℕ × Roster × Plan × Grid F
  let u : I → A := fun i => (r i,p i,w i,a' i,l i,Y i)
  have pos := fun i => (hb i).trans_le (hr i)
  have width := fun i => (pos i).trans_le (Nat.le_add_left (r i) (w i))
  have bound (i : I) : (r i:ℝ)*(w i+r i:ℕ) ≤ T i := (narrow_cover (pos i) hs).trans (le i)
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
  have raw := inp.seq ((Chart.paid_update P Q hs r (fun i => w i+r i)
    (fun i => (l i).1.1) _ _ _ hb hr (fun _ => Nat.le_add_left _ _)).mono le)
  have g := Fixed.var (F := F) (X := A × Grid F)
  have e := Fixed.var (F := F) (X := ((A × Grid F) × ℕ) × ℕ)
  have f := e.fst.fst.fst.snd
  have key := fixed_axis f.fst f.snd.snd.fst e.fst.snd
  have k := f.snd.snd.snd.fst.snd.snd.get key
  exact ((Paid.input (a := u)).pair raw.snd).seq
    (g.fst.fst.payRect g.fst.snd.snd.fst ((e.fst.fst.snd.get k).get e.snd) _ h
      (fun i => box_le (pos i) (width i) le_rfl (Nat.le_add_right _ _) (bound i)))

end NR53.Ordinary.Swap
