import FastLDMI.Execution.Subcall.Index
import FastLDMI.Execution.Subcall.PaidPages
import FastLDMI.Execution.Subcall.PaidTrials

/-! # Positivity at each actual expression in the service code -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Translation

def Funded {op : Task A B} (s : Translation op) := Paid s.code.run

theorem expr_funded {f : A → Pulse B} (h : Positive f) : (expr f).Funded :=
  paid_direct h

theorem graph_funded {f : A → Pulse B} (h : Positive f) : (graph f).Funded :=
  paid_direct h

theorem decode_funded {f : A → Pulse (Option B)} (h : Positive f) : (decode f).Funded :=
  paid_accepted h

theorem bind_funded {p : Pulse U} {f : U → Task A B} {g : ∀ u, Translation (f u)}
    (e : 0 < p.time) (h : (g p.val).Funded) : (bind p g).Funded :=
  paid_load e h

theorem growth_funded {w : Pages A B C} (h : w.Funded) (R D : ℕ) :
    (growth w R D).Funded := h.paid _ _

theorem trials_funded [DecidableEq I] [Field K] [DecidableEq K]
    {c : Marked.Controller (Fin n) I K} {α : I → ℤ}
    {w : Session (Packet (Fin n) I K) U V X}
    {d : Data (Fin n) I} {e : Exact (Marked.attempt c α) w.run}
    (h : w.Funded) : (trials w d e).Funded :=
  Trial.paid h d

end Translation

namespace Upper

variable {p : Rack T I K}

structure Funded (a : Upper p) : Prop where
  rebuild : a.rebuild.Funded
  watch : ∀ α, (a.watch α).Funded
  batch : ∀ α, (a.batch α).Funded

theorem Funded.staged {s : Pulse U} {f : U → Rack T I K} {a : ∀ x, Upper (f x)}
    (h : Funded (a s.val)) (v : 0 < s.time) : Funded (Upper.staged s f a) := by
  constructor
  · exact Translation.bind_funded v h.rebuild
  · exact fun w => Translation.bind_funded v (h.watch w)
  · exact fun w => Translation.bind_funded v (h.batch w)

theorem Funded.clear {a : Upper p} (h : a.Funded) : a.clear.Funded :=
  ⟨h.rebuild,h.watch,h.batch⟩

end Upper

end
end FastLDMI.Subcalls
