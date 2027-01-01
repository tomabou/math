import RAuxReduce

/-!
# First-order implementation of the auxiliary field operations

The operation code selects a fixed controller. Division exchanges two
block handles. The temporary numerator and denominator are dense arrays,
and the reduction routine gives a single bounded pair to the simulator.
No operation on a polynomial or on a fraction is primitive.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.FractionOps

variable {E : Type} {γ : Env E} {b : E → ℕ} {a c : ∀ w, Representation (b w)}

namespace Makes

def auxRawMul (hb : Num γ b) (ha : Reads γ (fun w => reprAux (b w) (a w)))
    (hc : Reads γ (fun w => reprAux (b w) (c w))) :
    Makes γ (fun w => rawMul (a w) (c w)) (fun w => reprAux (2*b w)) := by
  unfold rawMul
  refine (coeffProduct hb ha.left hc.left).bind ?_
  intro D δ σ s p hp
  refine ((coeffProduct hb ha.right hc.right).sub s).bind ?_
  intro T ε τ t q hq
  exact Makes.pure ((hp.sub t).denseBlock.join hq.denseBlock)

def auxRawSum (plus : Bool) (hb : Num γ b)
    (ha : Reads γ (fun w => reprAux (b w) (a w))) (hc : Reads γ (fun w => reprAux (b w) (c w))) :
    Makes γ (fun w => rawSum plus (a w) (c w)) (fun w => reprAux (2*b w)) := by
  unfold rawSum
  refine (coeffProduct hb ha.left hc.right).bind ?_
  intro D δ σ s u hu
  refine ((coeffProduct hb ha.right hc.left).sub s).bind ?_
  intro T ε τ t v hv
  refine (coeffCombine plus (hb.sub (s.trans t)) (hu.sub t) hv).bind ?_
  intro U η υ r p hp
  refine ((coeffProduct hb ha.right hc.right).sub (s.trans (t.trans r))).bind ?_
  intro Z ζ ρ z q hq
  exact Makes.pure ((hp.sub z).denseBlock.join hq.denseBlock)

def auxRawGate (op : Gate) (hb : Num γ b)
    (ha : Reads γ (fun w => reprAux (b w) (a w))) (hc : Reads γ (fun w => reprAux (b w) (c w))) :
    Makes γ (fun w => rawGate op (a w) (c w)) (fun w => reprAux (2*b w)) := by
  cases op with
  | add => exact auxRawSum true hb ha hc
  | sub => exact auxRawSum false hb ha hc
  | mul => exact auxRawMul hb ha hc
  | div => exact auxRawMul (c := fun w => swap (c w)) hb ha (hc.right.join hc.left)

def auxGate (op : Gate) (hb : Num γ b)
    (ha : Reads γ (fun w => reprAux (b w) (a w))) (hc : Reads γ (fun w => reprAux (b w) (c w))) :
    Makes γ (fun w => Job.auxGate op (a w) (c w)) (fun w => reprAux (b w)) := by
  unfold Job.auxGate
  refine (auxRawGate op hb ha hc).bind ?_
  intro D δ σ s z hz
  exact auxCompress (hb.sub s) hz

end Makes

/-- The same finite controllers work for every degree bound. -/
def auxiliaryOps : SimPrimitives reprAux where
  zero hb := Reads.constantAux Wire.zero hb
  one hb := Reads.constantAux Wire.one hb
  gate {_ _ _} op {_ _} hb ha hc := Makes.auxGate op hb ha hc
  test hb ha := Makes.auxTest hb ha

end SymbolicRank.Indexed
