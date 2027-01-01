import FastLDMI.Blocking.Pipe.Wide.Joint
import FastLDMI.Global.Finder.RequestFamily

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Global.Finder.Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips

theorem available {ω : BandInput.Swift.Reader} (sw : BandInput.Swift.Available ω) :
    Compressed.Available := by
  intro ε h
  obtain ⟨p,c,a⟩ := Mounted.uniform sw h
  obtain ⟨q,d,b⟩ := Epoch.Mounted.uniform h
  exact ⟨_,_,Combined.join a b h Combined.tested⟩

end
end FastLDMI.Blocking.Tree.Tier.Wide
