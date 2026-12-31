import Rank2.OnlineStrips.Wire
import Rank2.UniformForest.GF
set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

open OnlineLocal
universe u
variable {ι : Type u} {W : ι → Wire} {B : Wire} {α : Type 1}
    {z : α → ι} {g : Flow B W}

@[macro_inline] def largeWire (d : Layout view l) (hn : l.length ≤ n) (A : Wire) (V : I → Wire)
    (actual : R → Wire) (hv : ∀ r, actual r = V (view r))
    (e : ∀ w : Wire, (∀ v : Box view γ l, w = (v.value A V).wire) →
      GF g z c b) : GF g z c (b+1024*(n+1)+1) := by
  let s := Shape.imagine d A actual hv
  exact GF.charge _ (room d hn s) (e s.out fun _ => s.wire)

end Rank2.UniformForest.Balanced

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
variable {ι : Type u} {α : Type 1} {W : ι → Wire} {f : Flow B W} {z : α → ι}

@[macro_inline] def largeWire (A : Wire) (r : Result A Y e)
    (k : ∀ w : Wire, w = (resume r).wire → GF f z c b) :
    GF f z c (b+1024*(m+1)+1) := by
  cases r with
  | none => exact (k (.prod Flag Flag) rfl).mono le_rfl (by omega)
  | some t =>
    let f' := fun j : Ref Y => live (Slots (Y.forest.set j.idx) e) (Line m)
    have hf : ∀ j : Ref Y, f' j = Renovate.Bundle Y e j.idx := fun _ => rfl
    refine Balanced.largeWire (γ:=fun j => id (α:=Renovate.Names Y e j))
      t.book (Roots.length_le Y) A (Renovate.Bundle Y e) f' hf ?_
    intro w hw
    let D := Subtype (Hit (Renovate.load (Group.value A t.frames)))
    exact k (.prod w (.table D .field)) (congrArg
      (fun w => Wire.prod w (.table D .field)) (hw t.frames))
end Result
end Rank2.OnlineStrips

