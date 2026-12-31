import Rank2.Internal.AtRoots

/-! Quadratic overhead around a constant number of principal calls. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Growth Polynomial Cut

variable {I : Type} {m w t j L h d H : I → ℕ} {s : ℝ}

theorem overhead (m : I → ℕ) (k : ℕ) : Growth m 2 (fun i => (1+m i)*(1+m i)*k) := by
  have hp := (one m).pre (by norm_num) 1
  exact ((hp.mul hp).lift (by norm_num)).right _

theorem invoke_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => invokeW (m i) (w i)) := by
  refine (((overhead m 260).lift hs).add hw).mono (fun i => ?_)
  unfold invokeW subW Read.dataW Read.scatterW Code.matCost
  nlinarith

theorem three_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => threeW (m i) (w i)) := by
  have hz : 0 ≤ s := by linarith
  have he := ((one m).right 21).lift (by linarith : 1 ≤ s)
  have hv := (he.add he).add (invoke_growth hs hw)
  exact hv.add ((hv.add (hv.pre hz 1)).pre hz 1)

theorem verify_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => verifyW (m i) (w i)) := by
  have hz : 0 ≤ s := by linarith
  have hp := (((one m).lift (by linarith : 1 ≤ s)).right 3).pre hz 1
  have he := (((Star.pairs m).right 35).lift hs).add (((three_growth hs hw).pre hz 2).add hp)
  exact (invoke_growth hs hw).add (he.pre hz 1)

theorem survey_growth (m : I → ℕ) : Growth m 2 (fun i => surveyW (m i)) := by
  have hi : Growth m 2 (fun i => infoW (m i)) := by
    refine (overhead m 60).mono (fun i => ?_)
    unfold infoW activityW
    nlinarith
  exact (Docket.graph_growth m).add (hi.add (Star.area m Gate.crossW))

theorem single_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => singleW (m i) (w i)) :=
  ((survey_growth m).lift hs).add (verify_growth hs hw)

theorem locate_growth (m : I → ℕ) : Growth m 2 (fun i => locateW (m i)) := by
  refine (overhead m 260).mono (fun i => ?_)
  unfold locateW passW rowW
  nlinarith

theorem roster_growth (m : I → ℕ) : Growth m 1 (fun i => rosterW (m i)) :=
  (((one m).right 3).add ((one m).right 17)).add (((one m).left 14).pre (by norm_num) 1)

theorem classify_growth (m : I → ℕ) : Growth m 2 (fun i => classifyW (m i)) :=
  ((Docket.graph_growth m).add (Bag.extract_cost m)).add ((roster_growth m).lift (by norm_num))

theorem ordinary_growth (m : I → ℕ) : Growth m 2 (fun i => ordinaryW (m i)) := by
  have ht := (Docket.graph_growth m).add (Bag.prime_cost m)
  have hu : Growth m 2 (fun i => m i*(m i*13+1+2+2)+1+2) := by
    refine (overhead m 20).mono (fun i => ?_)
    nlinarith
  exact hu.add (ht.plus (by norm_num) 2)

theorem six_growth (m : I → ℕ) : Growth m 1 (fun i => sixW (m i)) := by
  have hl : (0:ℝ) ≤ 1 := by norm_num
  have hp := (Docket.produce_growth m 6).add (((one m).right 3).pre hl 1)
  exact (hp.pre hl 1).pre hl (Read.detectW 6 42)

theorem proceed_growth (hs : 2 ≤ s) (hw : Growth m s w) (hj : Growth m s j) :
    Growth m s (fun i => proceedW (m i) (w i) (j i)) := by
  have hz : 0 ≤ s := by linarith
  have he := ((one m).right 21).lift (by linarith : 1 ≤ s)
  have hv := (((he.add he).pre hz 6).pre hz 24).add hj
  have ht := ((three_growth hs hw).pre hz 6).add (hv.pre hz 1)
  exact (((six_growth m).lift (by linarith)).pre hz 24).add (ht.pre hz 1)

theorem atRoots_growth (hs : 2 ≤ s) (hw : Growth m s w) (hj : Growth m s j) :
    Growth m s (fun i => atRootsW (m i) (w i) (j i)) := by
  have hz : 0 ≤ s := by linarith
  have hu := ((locate_growth m).lift hs).add (proceed_growth hs hw hj)
  have hv := (verify_growth hs hw).add (hu.pre hz 1)
  have ht := ((classify_growth m).lift hs).add (((survey_growth m).lift hs).add hv)
  exact ((ordinary_growth m).lift hs).add ((hw.add ht).pre hz 1)

theorem poly_sub (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => subH P (m i) (h i) (d i)) := by
  have pb := Poly.eval P ((ph.add pd).add pm)
  have ps := (pm.mul ((pb.add (Poly.const L 12)).add (Poly.const L 3))).add (Poly.const L 2)
  exact (ph.envelope pb).envelope (pb.envelope ps)

theorem poly_survey (ph : Poly L h) : Poly L (fun i => surveyH (h i)) :=
  ph.envelope ((Poly.const L 12).envelope (ph.staticMax (cap Gate.probe)))

theorem poly_shift (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => shiftH P (m i) (h i) (d i)) :=
  (ph.envelope (Poly.const L 12)).envelope (poly_sub P pm ph pd)

theorem poly_verify (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => verifyH P (m i) (h i) (d i)) :=
  (poly_sub P pm ph pd).envelope
    ((Poly.const L 12).envelope (ph.envelope (poly_shift P pm ph pd)))

theorem poly_single (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => singleH P (m i) (h i) (d i)) :=
  (poly_survey ph).envelope (poly_verify P pm ph pd)

theorem poly_six (ph : Poly L h) : Poly L (fun i => sixH (h i)) :=
  (ph.staticMax (cap (Read.test 6))).envelope ((Docket.poly_produce 6 ph).envelope (Poly.const L 2))

theorem poly_atRoots (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d)
    (pH : Poly L H) : Poly L (fun i => atRootsH P (m i) (h i) (d i) (H i)) := by
  have p := Poly.const L 12
  have hv := ph.envelope p
  have pt := (ph.envelope (poly_six ph)).envelope ((ph.envelope
    (poly_shift P pm ph pd)).envelope (hv.envelope pH))
  have pu := (poly_verify P pm ph pd).envelope (p.envelope pt)
  have pa := hv.envelope ((poly_survey ph).envelope pu)
  exact hv.envelope ((Poly.eval P ((ph.add pd).add pm)).envelope pa)

end Rank2.Internal.Sack
