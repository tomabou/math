import FastLDMI.Audit.Field.Fixed

/-! At a case split over a sum, a copy of a temporary can be replaced
by a scalar comparison against the width of the left segment. This
criterion is checked at every occurrence, including unselected arms. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI

def copy : Control → Bool
  | .skip | .seq _ _ => true
  | _ => false

def attached : Control → Bool
  | .seq a b | .pair a b | .scan _ _ a b => attached a && attached b
  | .cond p a b | .casesOpt p a b => attached p && attached a && attached b
  | .casesSum p a b => copy p && attached p && attached a && attached b
  | .tab _ _ a => attached a
  | _ => true

def wiredAt (w : Control × Control × Control × Control) :=
  attached w.1 && attached w.2.1 && attached w.2.2.1 && attached w.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem tag_ok : wiredAt (frames ℚ 0 0 0) = true := by
  decide +kernel

theorem splits (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    wiredAt (frames K n x y) = true := by
  rw [frames_eq]
  exact tag_ok

end FastLDMI.Audit.FieldCheck
