import FastLDMI.TS2.Activation.Price
import FastLDMI.Window.Epoch.Batch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Activation

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

theorem clipped (a : Arbor.Real P C h q L t) :
    Tier.Clipped 0 .empty C h t := by
  induction a with
  | point => exact .point
  | pair => exact .pair
  | @fork C h q L l f x M v b k ih =>
    refine .fork (fun z => ?_) (fun r => (Nat.not_lt_zero _ r).elim) ih
    have u : none = some h := z _ b.center
    cases u

theorem normal (f : Arbor.Forest P All y L) : Tier.Normal 0 .empty All y :=
  fun i a => clipped (f.stored i a)

theorem single (m : V → V) (B : Matrix V V K) (h : V) :
    Motion.Stopped m B {h} := by
  rintro a ⟨z,b,w,v,_⟩
  exact v ((mem_singleton.mp z).trans (mem_singleton.mp w).symm)

end Activation

end
end FastLDMI.TS2
