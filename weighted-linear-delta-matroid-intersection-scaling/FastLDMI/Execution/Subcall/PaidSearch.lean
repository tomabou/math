import FastLDMI.Execution.Subcall.PaidEntry

/-! # Decoding, search and answer, including the failure branch -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

theorem cases_pos (o : Option A) (l : Unit → Pulse B) (r : A → Pulse B) :
    0 < (Pulse.cases o l r).time :=
  Nat.add_pos_left (Nat.succ_pos _) _

theorem verified_pos {P : A → Prop} (p : Pulse A) (w : P p.val)
    (g : ∀ x, P x → Pulse B) : 0 < (Pulse.verified p w g).time :=
  Nat.add_pos_left (Nat.succ_pos _) _

theorem invoke_pos (v : MM.Result A) : 0 < (Pulse.invoke v).time :=
  Nat.add_pos_left (Nat.succ_pos _) _

namespace Upper
variable [DecidableEq I] [Field K] [DecidableEq K]
  {c : Marked.Controller (Fin n) I K} {d : Data (Fin n) I}
  {r : Cache.Rig (Fin n) I K m}
  {find : Cache.Rig.Exposed (Fin n) I K → Pulse (Marked.Answer (Fin n) I)}

theorem search_funded (e : Positive find) (α : I → ℤ) :
    (search c r find α).Funded := by
  constructor
  · intro a x
    exact ServiceTime.bind_pos _ _
  · exact ⟨fun _ => ServiceTime.bind_pos _ _, e⟩
  · intro a x
    exact cases_pos _ _ _

theorem make_funded [Fintype I] {h : c.side.locate = r.locate (Platter.procedure find)}
    (e : Positive find) : (make c d r find h).Funded := by
  constructor
  · exact Translation.expr_funded (fun _ => ServiceTime.bind_pos _ _)
  · exact fun _ => Translation.expr_funded (fun _ => ServiceTime.bind_pos _ _)
  · intro α
    exact Translation.trials_funded (e:=attempt c r find h α) (search_funded e α)

end Upper

end
end FastLDMI.Subcalls
