import Rank2.Internal.Receipt

/-! For two chosen seed edges, check both candidate orders. The
orientation comparison is two constant-size block comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j p q x y t v k : Fin m} {u : Bool}
    {a c e f : SiteAddr D m} {L : Library d m} {H : Polynomial ℕ}

def Arc (W : Cells m K) (V : Set (Fin m)) (i j p q x y : Fin m) :=
  x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ arrow W i j p q x y

def Cycle (W : Cells m K) (V : Set (Fin m)) (i j p q x y t : Fin m) :=
  x ∈ V ∧ y ∈ V ∧ t ∈ V ∧ Triangle (arrow W i j p q) x y t

omit [DecidableEq K] [Field K] in
theorem cycle_iff (W : Cells m K) (V : Set (Fin m)) (i j p q x y t : Fin m) :
    Cycle W V i j p q x y t ↔
    targets (Arc W V i j p q) (Arc W V i j p q) (flip (Arc W V i j p q)) x y t := by
  unfold Cycle targets Arc flip Triangle; tauto

def arc (P : Code D (Data d m)) (a c e f : SiteAddr D m) (x y : Fin m) :=
  if x = y then (Code.flag false : Code D Flag) else
  both (there P x) (both (there P y)
    (either (Reads.check (reader P) (.inr 2) (.addr x) (.addr y) a c)
            (Reads.check (reader P) (.inr 2) (.addr x) (.addr y) e f)))

def cycle (P : Code D (Data d m)) (o : Fin m) (L : Library d m)
    (a c e f : SiteAddr D m) :=
  let E := arc P a c e f
  Scout.seek o L E E (flip E)

def Missing (W : Cells m K) (V : Set (Fin m)) (i j p q x y : Fin m) :=
  x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ ¬Match W i j p q x y

def missing (P : Code D (Data d m)) (a c e f : SiteAddr D m) (x y : Fin m) :=
  if x = y then (Code.flag false : Code D Flag) else
  both (there P x) (both (there P y)
    (opposite (either (Reads.check (reader P) (.inr 4) a c (.addr x) (.addr y))
                      (Reads.check (reader P) (.inr 4) e f (.addr x) (.addr y)))))

namespace View
variable (hv : View g b h P X z V v W) (ha : At g a X i) (hc : At g c X j)
    (he : At g e X p) (hf : At g f X q)
include hv ha hc he hf

theorem arc_ok : Scout.Rules g (arc P a c e f) X (Arc W V i j p q) time (peak h) := by
  intro x y
  rw [arc,Arc]
  split
  · next hh =>
    exact (Tests.make (Cost.flag g X false) (by simp [hh])).weaken
      (by unfold time; omega) (Nat.zero_le _)
  · next hh =>
    rw [and_iff_right hh]
    exact ((hv.at_ok x).both ((hv.at_ok y).both
      ((Reads.same hv.reads (at_const ..) (at_const ..) ha hc).either
        (Reads.same hv.reads (at_const ..) (at_const ..) he hf)))).weaken
        (by unfold time fee; omega) (by unfold peak; omega)

theorem cycle_ok (o : Fin m) (hl : BoolMM.Correct L w H) :
    Yields g (cycle P o L a c e f) X (Found (Cycle W V i j p q))
      (Scout.seekW m time w) (peak h) :=
  Scout.seek_ok o hl (hv.arc_ok ha hc he hf) (hv.arc_ok ha hc he hf)
    (fun x y => hv.arc_ok ha hc he hf y x) (cycle_iff W V i j p q)

theorem missing_ok :
    Scout.Rules g (missing P a c e f) X (Missing W V i j p q) time (peak h) := by
  intro x y
  rw [missing,Missing]
  split
  · next hh =>
    exact (Tests.make (Cost.flag g X false) (by simp [hh])).weaken
      (by unfold time; omega) (Nat.zero_le _)
  · next hh =>
    rw [and_iff_right hh]
    exact ((hv.at_ok x).both ((hv.at_ok y).both
      ((Reads.orbit hv.reads ha hc (at_const ..) (at_const ..)).either
        (Reads.orbit hv.reads he hf (at_const ..) (at_const ..))).opposite)).weaken
        (by unfold time fee; omega) (by unfold peak; omega)

end View
end Rank2.Internal.Star.Panel
