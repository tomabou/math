import Rank2.OnlineStrips.Ready
import Rank2.UniformForest.Balanced

/-! Reconstruct the register type in one paid pass over the balanced
tree. Index types only enter erased fields of wire constructors. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

namespace Result
universe u
variable {ι : Type u} {α : Type} {W : ι → Wire} {f : Flow B W} {z : α → ι}

@[macro_inline] def mat (I J : Type) : Wire := .table I (.table J .field)

@[macro_inline] def live (I J : Type) : Wire :=
  .prod (mat I J) (.prod (mat I I) (mat I J))

@[macro_inline] def withWire (A : Wire) (r : Result A Y e)
    (k : ∀ w : Wire, w = (resume r).wire → FF' f z c b) :
    FF' f z c (b+1024*(m+1)+1) := by
  cases r with
  | none => exact (k (.prod Flag Flag) rfl).mono le_rfl (by omega)
  | some t =>
    let f' := fun j : Ref Y => live (Slots (Y.forest.set j.idx) e) (Line m)
    have hf : ∀ j : Ref Y, f' j = Renovate.Bundle Y e j.idx := fun _ => rfl
    refine Balanced.withWire (γ:=fun j => id (α:=Renovate.Names Y e j))
      t.book (Roots.length_le Y) A (Renovate.Bundle Y e) f' hf ?_
    intro w hw
    let D := Subtype (Hit (Renovate.load (Group.value A t.frames)))
    exact k (.prod w (.table D .field)) (congrArg
      (fun w => Wire.prod w (.table D .field)) (hw t.frames))
end Result
end Rank2.OnlineStrips
