import NR15.Digit.Frame
import NR53.RapidSource

/-! Projection to the physical input. Inactive rectangular panels and
the abstract recovery index are absent from this representation. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Branched
variable {F : Type} [Field F] [DecidableEq F]

abbrev Bare (F : Type) := (Ordinary.Answer × Tail × Surface F) × Mem Bool × Chart.Marks F

def skinData (x : Front.Data F) : Front.Data F :=
  (x.1,x.2.1,(fun _ _ => 0),x.2.2.2)

def skinFrame (w : Front.FrameAt F) : Front.FrameAt F :=
  (w.1,w.2.1,w.2.2.1,skinData w.2.2.2.1,w.2.2.2.2)

def skinPile (g : Front.Pile F) : Front.Pile F :=
  (g.1,g.2.1,fun i => skinFrame (g.2.2 i))

def skin (z : Depot F) : Depot F :=
  (((skinData z.1.1.1,z.1.1.2),z.1.2),fun i => skinPile (z.2 i))

def bare (s : Frame F) : Bare F :=
  ((s.1.1,s.1.2.1,skin s.1.2.2.1.1,s.1.2.2.1.2),s.2)

def Sums (s : Frame F) := Rounds.Summed s.1.2.2.1.1

def Stage.record (t : Stage F) (s : Frame F) := (t.task,bare s)

end NR15.Digit
