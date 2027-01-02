import NR15.Flag.ShelfSource

/-! Constant-cost card lookup, including tiny ledgers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
   {w : X → Place F} {j : X → ℕ} {u : X → Station F}
   (b : Fixed F w) (d : Fixed F j) (l : Fixed F u)

include b in
theorem fixed_depth : Fixed F (fun x => depth (w x)) :=
  b.seq (show Fixed F (fun x : Place F => depth x) by circuit)

theorem fixed_newborn : Fixed F (fun x : (ℕ × ℕ) × ℕ × ℤ =>
    newborn x.1.1 x.1.2 x.2.1 x.2.2) := by
  have q := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ × ℤ)
  exact (((Fixed.num 1).pair q.fst.snd.empty).pair
    ((q.fst.snd.lt q.snd.fst).empty.pair (q.snd.snd.empty.pair q.fst.fst.empty))).pair
    q.fst.snd.empty

include b d in
theorem fixed_tiny : Fixed F (fun x => tiny (w x).1 (depth (w x)+1) (j x)) := by
  have r := b.fst.fst.fst
  have k := (fixed_depth b).inc (Fixed.num 1)
  have p := (b.pair d).seq (show Fixed F (fun z : Place F × ℕ =>
    Fold.Panel.peer z.1.1 z.2) by circuit)
  have t := (b.pair d).seq (show Fixed F (fun z : Place F × ℕ => Fold.Panel.serial z.1.1 z.2) by circuit)
  exact ((t.pair p).pair ((Level.fixed_count r).pair
    (Slice.fixed_wage r k p))).seq fixed_newborn

include l d
theorem fixed_cardAt : Fixed F (fun x => cardAt (u x) (j x)) := by
  have h := (l.pair d).seq (show Fixed F (fun z : Station F × ℕ => lowerAt z.1.1 z.2) by circuit)
  exact (h.eq (Fixed.num 0)).by_test (fixed_tiny l.fst d)
    (l.snd.snd.get (h.dec (Fixed.num 1)))

theorem fixed_tipInfo : Fixed F (fun x => tipInfo (u x) (j x)) := by
  have r := l.fst.fst.fst.fst
  exact (l.snd.fst.inc d).pair ((d.lt (Level.fixed_count r)).pair
    (Slice.fixed_wage r ((fixed_depth l.fst).inc (Fixed.num 1)) d))

end NR15.Flag.Ordered.Bottom
