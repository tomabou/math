import NR53.PackSlots
import NR53.PackRecords

/-! Build every inverse address before the recovery program is entered. This pass contains no scans inside a per-axis loop. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)
include b m
theorem pay_pureNum : Paid F a (fun i => (a i).pureNum) T := by
  have v := Fixed.var (F:=F) (X:=Board × Ids)
  have j := Fixed.var (F:=F) (X:=(Board × Ids) × ℕ)
  have t := j.fst.snd.snd.get j.snd
  exact (Paid.input.pair (pay_pure a b m)).seq
    (Refine.paid_last v.snd.fst (j.fst.fst.fst.snd.get t).fst _ b
      (fun i => (Nat.cast_le.mpr (a i).listed_pure.le).trans (m i)))

theorem pay_positions (k : I → ℕ) :
    Paid F (fun i => (a i,k i)) (fun i => (a i).positions (k i)) T := by
  have t := pay_pureNum (F:=F) a b m
  have u := pay_back (pay_units (F:=F) a b m) b (fun i =>
    (Nat.cast_le.mpr (a i).listed_units.le).trans (m i))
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
  have other := (o.snd.fst.neg.both (fixed_at h i.snd).neg).branch two zero
  have r := o.snd.fst.branch one other
  have p := v.fst.pair (l.pair (t.pair u))
  exact (Paid.input.pair (Paid.input.fst.seq p)).seq
    (z.fst.fst.fst.fst.fst.payTab ((Fixed.num 0).pair (.num 0)) r _ b m)

end NR53.Packing
