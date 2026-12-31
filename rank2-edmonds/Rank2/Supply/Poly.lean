import Rank2.Supply.Rates

/-! Polynomial-majorant rules used for the peak at fixed dimension.
No cost constant or execution length appears in the height recurrence. -/

set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial
variable {α : Type} {L m d h k b q t : α → ℕ}


theorem Poly.larger (ha : Poly L h) (hb : Poly L b) :
    Poly L (fun i => max (h i) (b i)) :=
  (ha.add hb).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem Poly.exponent (ha : Poly L h) (j : ℕ) :
    Poly L (fun i => h i ^ j) := by
  induction j with
  | zero => simpa using (Poly.const L 1)
  | succ j ih => simp only [pow_succ];exact ih.mul ha

namespace Local.Improve
open History

theorem pslots (hk : Poly L k) : Poly L (fun i => slots (k i)) :=
  (Poly.const L 64).mul (hk.exponent 4)

theorem pcap (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun i => Flat.cap (m i) (h i)) :=
  (((Poly.const L 2).mul hm).mul (hh.add (Poly.const L 5))).add (Poly.const L 2)

theorem ptax (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun i => Flat.tax (m i) (h i)) :=
  (((Poly.const L 4).mul (pcap hm hh)).add hh).add (Poly.const L 15)

theorem pbump (P : ℕ[X]) (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun i => Keys.bump P (2*m i) (h i)) := by
  have hb := (hh.add hh).add (Poly.const L 3)
  exact hb.add (Poly.eval P ((hh.add ((Poly.const L 2).mul hm)).add hb))

theorem pcheck (ht : Poly L t) : Poly L (fun i => Keys.Tree.checkH (t i)) :=
  (Poly.const L 128).mul (ht.add (Poly.const L 1))

theorem pcollide (hm : Poly L m) (hk : Poly L k) (hh : Poly L h) :
    Poly L (fun i => Sweep.collideH (m i) (k i) (h i)) := by
  have hu := Poly.const L 2
  have hv := Poly.const L 8
  have hq := hu.mul ((hk.exponent 2).add (Poly.const L 1))
  have hs := (hh.mul hq).add (hq.mul (((hh.mul hq).add (hh.mul (hq.mul hq))).add hq))
  have ht := (hh.add hs).add hu
  exact ((hu.mul ht).add ((hu.mul hm).mul (ht.add hv))).add hv

end Local.Improve
end Rank2

