import NR15.SweepScan.Reduction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

open Nested.Seats

def center (n : ℕ) (f : Mem ℕ) :=
  largest (fun _ => true) (fun i => ((counts f n).1 i:ℤ)) n

theorem opposite (f : Mem ℕ) (n i : ℕ) :
    freq f n i + outside f n i = n := by
  unfold freq outside
  exact (card_filter_add_card_filter_not (s:=range n) (p:=fun j => f j = i)).trans (card_range _)

theorem bigger (f : Mem ℕ) (p : i < n) :
    freq f n i ≤ freq f n (center n f) := by
  have w := (largest_spec (fun _ => true) (fun j => ((counts f n).1 j:ℤ)) n i p rfl).2
  rw [hist,hist] at w
  exact Int.ofNat_le.mp w

theorem pay_center (s : ι → Front.Data F)
    (b : Budget T) (p : ∀ i, ((s i).1.1:ℝ) ≤ T i) :
    Paid F s (fun i => center (s i).1.1 (s i).2.1) T := by
  have a := Fixed.var (X:=Front.Data F) (F:=F)
  have v := Fixed.var (X:=(Front.Data F × ℕ) × Nested.Seats.Pair) (F:=F)
  have k := v.fst.fst.snd.fst.get v.fst.snd
  have e := v.snd.fst.get k
  have c : Paid F s (fun i => counts (s i).2.1 (s i).1.1) T :=
    a.fst.fst.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
      ((v.snd.fst.put k (e.inc (Fixed.num 1))).pair (v.snd.snd.put v.fst.snd e)) _ b p
  have d := Fixed.var (X:=ℕ × Mem ℕ) (F:=F)
  have y := Fixed.var (X:=(ℕ × Mem ℕ) × ℕ) (F:=F)
  exact ((a.fst.fst.paid _ b).pair c.fst).seq (d.fst.argmax (.bit true)
    (y.fst.snd.get y.snd).asInt _ b p)


end NR15.Rake
