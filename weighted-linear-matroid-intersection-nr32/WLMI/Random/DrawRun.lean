import WLMI.Random.RawTape
import WLMI.Language.Clock

/-!
# Loading independent bits, one draw or one store at a time

A tape fixes the outcomes of the random instructions. The interpreter
visits every leaf and constructs the corresponding pairs and arrays.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {F : Type u} {K : Type v}

namespace Draw
open Log

def sample {K : Type u} : (d : Draw) → d.Space → Log (Value K)
  | .empty, _ => step fun _ => done .unit
  | .fair, b => step fun _ => done (.bit b)
  | .pair p q, w =>
    bind (p.sample w.1) fun a =>
    bind (q.sample w.2) fun b => step fun _ => done (.prod a b)
  | .array n p, w =>
    bind (fill n (fun i => p.sample (w i))) fun a => done (.array a)

theorem sample_eval (d : Draw) (w : d.Space) :
    (d.sample (K:=K) w).eval = (d.load w,d.source.cost) := by
  induction d with
  | empty | fair => rfl
  | pair p q ip iq =>
    simp only [sample,eval_bind,ip,iq,source,LV.Source.cost,load,eval,addCost,add_assoc]
  | array n p ih =>
    simp only [sample,eval_bind,eval_fill,ih,source,LV.Source.cost,load,eval,addCost,
      tableRun,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,add_zero]

end Draw

end WLMI.Twin
