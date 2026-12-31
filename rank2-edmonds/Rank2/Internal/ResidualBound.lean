import Rank2.Internal.Marked
import Rank2.Internal.BagExtract

/-! Work and height estimates for the non-universal final cases. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Docket
open Polynomial Growth Frag

variable {α : Type} {L m h d w t : α → ℕ} {s ε : ℝ} {need : Bool}

theorem graph_growth (m : α → ℕ) : Growth m 2 (fun i => graphW (m i)) :=
  ((Growth.one m).mul (((Growth.one m).right 13).plus (by norm_num) 2)).lift (by norm_num)

theorem prep_growth (m : α → ℕ) : Growth m 2 (fun i => Prepared.prepW (m i)) :=
  (Bridge.area_growth m 4).add (((Growth.one m).right 8).lift (by norm_num))

theorem produce_growth (m : α → ℕ) (k : ℕ) :
    Growth m 1 (fun i => Read.produceW (m i) k 42) :=
  ((Growth.one m).right (k*(24+Read.dataW k 42+cap (Frag.choose k)+32+1)+1+2)).pre (by norm_num) 1

theorem tiny_growth (m : α → ℕ) : Growth m 2 (fun i => tinyW (m i)) := by
  have hl : (0:ℝ) ≤ 1 := by norm_num
  have hp := (produce_growth m 5).add (((Growth.one m).right 3).pre hl 1)
  exact (prep_growth m).add (((hp.pre hl 1).pre hl (Read.detectW 5 42)).lift (by norm_num))

theorem scan_growth (m : α → ℕ) : Growth m 2 (fun i => scanW (m i)) := by
  have hl : (0:ℝ) ≤ 1 := by norm_num
  have hu : (1:ℝ) ≤ 2 := by norm_num
  have hm := Growth.one m
  have ht := (((hm.left 12).plus hl 3).lift hu).add
    ((hm.mul ((hm.left 25).plus hl 5)).lift (by norm_num))
  have hy := (graph_growth m).add (ht.plus (by norm_num) 3)
  have hp := (produce_growth m 4).add ((hm.right 3).pre hl 1)
  exact hy.add (((Star.pairs m).right (Read.detectW 4 42+1)).add (hp.lift hu))

theorem answer_growth (m : α → ℕ) : Growth m 1 (fun i => answerW (m i)) := by
  have hl : (0:ℝ) ≤ 1 := by norm_num
  exact (((produce_growth m 5).add (((Growth.one m).right 3).pre hl 1)).pre hl 1).pre hl 0

theorem large_growth (hs : 2 ≤ s) (hw : Growth m s w) (ht : Growth m s t) :
    Growth m s (fun i => largeW (m i) (w i) (t i)) := by
  have hz : 0 ≤ s := by linarith
  have hp := hw.add ((answer_growth m).lift (by linarith))
  have hq := ((graph_growth m).add (Bag.prime_cost m)).lift hs
  have hr := hq.add ((hp.add ht).pre hz 1)
  have hv := ((scan_growth m).lift hs).add hr
  have hc := (((Star.pairs m).right (Prepared.checkW+2)).plus (by norm_num) 1).lift hs
  exact ((prep_growth m).lift hs).add (hc.add (hv.pre hz 1))

theorem poly_produce (n : ℕ) (ph : Poly L h) :
    Poly L (fun i => Read.produceH n (h i)) := by
  have ps := ph.staticMax (cap (Frag.choose n))
  exact ((Poly.const L n).mul ((ps.add (Poly.const L 12)).add (Poly.const L 3))).add
    (Poly.const L 2)

theorem poly_tiny (ph : Poly L h) : Poly L (fun i => tinyH (h i)) :=
  ph.envelope ((ph.staticMax (cap (Read.test 5))).envelope
    ((poly_produce 5 ph).envelope (Poly.const L 2)))

theorem poly_prime (P : ℕ[X]) (ph : Poly L h) (pd : Poly L d) (pm : Poly L m) :
    Poly L (fun i => primeH (m i) (d i) (h i) P) :=
  (Poly.eval P ((ph.add pd).add pm)).envelope
    ((Poly.const L 0).envelope ((poly_produce 5 ph).envelope (Poly.const L 2)))

theorem poly_large (P Q : ℕ[X]) (ph : Poly L h) (pd : Poly L d) (pm : Poly L m) :
    Poly L (fun i => largeH (m i) (d i) (h i) P Q) := by
  have ps := ph.envelope ((ph.staticMax (cap (Read.test 4))).envelope
    ((poly_produce 4 ph).envelope (Poly.const L 2)))
  have pt := (ph.envelope (Poly.const L 12)).envelope
    ((poly_prime P ph pd pm).envelope (Poly.eval Q ((ph.add pd).add pm)))
  exact ph.envelope ((ph.staticMax (cap Tableau.inspect)).envelope (ps.envelope pt))

theorem bits (P Q : ℕ[X]) : ∃ J : ℕ[X], ∀ h d m,
    max (tinyH h) (largeH m d h P Q) ≤ J.eval (h+d+m) := by
  let L := fun x : ℕ × ℕ × ℕ => x.1+x.2.1+x.2.2
  have ph : Poly L (fun x => x.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun x => x.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun x => x.2.2) := Poly.basic (fun _ => by unfold L; omega)
  obtain ⟨J,hJ⟩ := (poly_tiny ph).envelope (poly_large P Q ph pd pm)
  exact ⟨J,fun h d m => hJ (h,d,m)⟩

end Rank2.Internal.Cut.Docket
