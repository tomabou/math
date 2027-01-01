import FastLDMI.Audit.Operands.Activate
import FastLDMI.Global.Spoke.Harvest
import FastLDMI.Platter.Read
import FastLDMI.Platter.Resolve
import FastLDMI.Global.Delivery.Leaf

/-! Expand the complete visit order. Only the enabled writers run, each on the actual prior result. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Spoke
open scoped Matrix
noncomputable section

variable {V W U K : Type}

def engineCalls (o : V → Engine V K) (y : V → K) : List V → (V → K) × ℕ
  | [] => (y,3)
  | i::l =>
    let z := engineCalls o y l
    let u := o i z.1
    (u.val,9+z.2+u.time)

theorem engines (o : V → Engine V K) (y : V → K) (l : List V) :
    engineCalls o y l = ((visit l o y).val,(visit l o y).time) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [engineCalls,ih]
    exact Prod.ext (Audit.Operands.visit_exact i l o y).1.symm
      (Audit.Operands.visit_exact i l o y).2.symm

variable [DecidableEq U]

def writerCalls (e : U → V) (m : V → V) (r : V → Writer V) (D : Finset U)
    (b : V → Bool) : List U → (V → Bool) × ℕ
  | [] => (b,3)
  | i::l =>
    let z := writerCalls e m r D b l
    if i ∈ D then
      let u := r (m (e i)) (e i) z.1
      (u.val,7+z.2+(18+u.time))
    else (z.1,7+z.2+7)

theorem writers (e : U → V) (m : V → V) (r : V → Writer V) (D : Finset U)
    (b : V → Bool) (a : Axis U) :
    writerCalls e m r D b a.indices =
      ((enlistAll a e m r D b).val,(enlistAll a e m r D b).time) := by
  unfold enlistAll
  induction a.indices with
  | nil => rfl
  | cons i l ih =>
    rw [writerCalls,ih,Pulse.roll]
    have h := Audit.Operands.enlist_exact e m r D i
      (Pulse.roll l ref b (enlist e m r D)).val
    by_cases d : i ∈ D <;> simp only [d,↓reduceIte,ref_val,ref_time] at h ⊢ <;>
      rw [h.1,h.2] <;> congr 1 <;> omega

end
end FastLDMI.CellAudit

/-! The costs of the actual continuations in the two demand paths and the delivery path. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
open scoped Matrix
noncomputable section

variable {V W U K : Type}

theorem pull_time [DecidableEq V] [Field K] (v : Axis V) (a : Axis U)
    (e : U → V) (q : V → ℤ) (z : Cell V K) (j : U) :
    let y := Platter.unit v (e j) K
    let c := z.matrix y.val
    (Platter.pull v a e q z j).time = 12+y.time+c.time+
      (Pulse.tab a (Platter.leadCell e z c.val (q (e j)))).time := by
  simp only [Platter.pull,bind_time,Pulse.read,ref_time,ref_val]
  omega

theorem extract_time [DecidableEq V] (v : Axis V) (m : V → V)
    (w : V → Writer V) (D : Finset V) :
    let a := Pulse.tab v ref
    let b := Pulse.tab v fun _ => ref false
    let y := enlistAll v a.val m w D b.val
    (Platter.extract v ((m,w),D)).time = 15+a.time+b.time+y.time+
      (Pulse.mask v (Pulse.read y.val)).time := by
  simp only [Platter.extract,bind_time,Pulse.fst,Pulse.snd]
  omega

theorem harvest_time [DecidableEq U] (a : Axis U) (e : U → V) (ind : V → U)
    (f : U → Pulse (Finset U)) (m : V → V) (r : V → Writer V)
    (i : V) (b : V → Bool) :
    let D := f (ind i)
    (Spoke.harvest a e ind f m r i b).time =
      5+D.time+(enlistAll a e m r D.val b).time := by
  simp only [Spoke.harvest,bind_time,Pulse.read]
  omega

theorem evaluate_cores (w : Axis W) (s : Delivery.Stage V K) (X : Matrix V W K) :
    (Delivery.evaluate w s X).val = (fun j => (s.core (Xᵀ j)).val) ∧
    (Delivery.evaluate w s X).time = 4+Scan.Machine.Code.visits
      (fun j => 6+(s.core (Xᵀ j)).time) w.indices := by
  refine ⟨rfl,?_⟩
  simp only [Delivery.evaluate,Pulse.tab,bind_time,Pulse.read,ref_time,ref_val]
  simp only [← add_assoc]

end
end FastLDMI.CellAudit
