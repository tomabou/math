import NR15.Tier.IbSlots
import NR53.PackSlotCost
import NR53.PackRecords

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)
include b m
theorem pay_units_lit : Paid F a (fun i => (a i).units_lit) T := by
  have z := Fixed.var (F:=F) (X:=Board)
  have v := Fixed.var (F:=F) (X:=Board × ℕ)
  exact z.fst.fst.fst.enumerate
    (((v.fst.fst.snd.get v.snd).snd.fst.neg.both (fixed_at v.fst v.snd).neg).both
      (v.fst.fst.snd.get v.snd).snd.snd) _ b m


theorem pay_positions_lit (k : I → ℕ) :
    Paid F (fun i => (a i,k i)) (fun i => (a i).positions_lit (k i)) T := by
  have t := pay_pureNum (F:=F) a b m
  have u := pay_back (pay_units_lit (F:=F) a b m) b (fun i =>
    (Nat.cast_le.mpr (a i).listed_units_lit.le).trans (m i))
  have v := pay_shared (F:=F) a b m
  have l := pay_back v b (fun i => (Nat.cast_le.mpr (a i).listed_shared.le).trans (m i))
  let Y := (Board × ℕ) × ℕ × Mem ℕ × Mem ℕ × Mem ℕ
  have i := Fixed.var (F:=F) (X:=Y × ℕ)
  have z := Fixed.var (F:=F) (X:=Y)
  have h := i.fst.fst.fst
  have o := h.fst.snd.get i.snd
  have d := i.fst.fst.snd
  have y := i.fst.snd
  have one := (fixed_busy h i.snd).branch
    ((Fixed.num 1).pair (d.inc (y.snd.fst.get i.snd)))
    ((Fixed.num 1).pair ((d.inc y.fst).inc (y.snd.snd.fst.get o.fst)))
  have two := (Fixed.num 2).pair (((Fixed.num 2).times d).inc (y.snd.snd.snd.get i.snd))
  have zero : Fixed F (fun _ : Y × ℕ => ((0:ℕ),(0:ℕ))) := (Fixed.num 0).pair (.num 0)
  have other := ((o.snd.fst.neg.both (fixed_at h i.snd).neg).both o.snd.snd).branch two zero
  have r := o.snd.fst.branch one other
  have p := v.fst.pair (l.pair (t.pair u))
  exact (Paid.input.pair (Paid.input.fst.seq p)).seq
    (z.fst.fst.fst.fst.fst.payTab ((Fixed.num 0).pair (.num 0)) r _ b m)

theorem pay_loom_lit (g : I → Grid F) :
    Paid F (fun i => (g i,a i)) (fun i => (a i).bloom (g i)) T := by
  have h := pay_hubs (F:=F) a b m
  have c := pay_pure (F:=F) a b m
  have u := pay_units_lit (F:=F) a b m
  have z := (pay_shared (F:=F) a b m).fst.pair (h.fst.pair (c.fst.pair u.fst))
  have w : Fixed F (fun p : Grid F × ℕ => p.2) := Fixed.right
  have r := pay_records a b m g w
  have p := pay_pairs a b m g w
  exact (Paid.input.snd.seq z).pair
    (Paid.input.fst.pair (r.pair (p.pair (Paid.input.snd.seq u.snd))))

end NR53.Packing

