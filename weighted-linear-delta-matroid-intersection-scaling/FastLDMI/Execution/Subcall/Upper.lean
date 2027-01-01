import FastLDMI.Execution.Subcall.Code

/-! # Translation of the three installed upper procedures -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

structure Upper (p : Rack T I K) where
  rebuild : Translation p.rebuild
  watch : ∀ α, Translation (p.watch α)
  batch : ∀ α, Translation (p.batch α)

namespace Upper
variable {p : Rack T I K}

def staged (s : Pulse U) (f : U → Rack T I K) (a : ∀ x, Upper (f x)) :
    Upper (Spiral.staged s f) where
  rebuild := Translation.bind s (f:=fun u => (f u).rebuild) (fun u => (a u).rebuild)
  watch α := Translation.bind s (f:=fun u => (f u).watch α) (fun u => (a u).watch α)
  batch α := Translation.bind s (f:=fun u => (f u).batch α) (fun u => (a u).batch α)

def clear (v : Upper p) : Upper (Concrete.clear p) :=
  ⟨v.rebuild,v.watch,v.batch⟩

variable [DecidableEq I] [Field K] [DecidableEq K]
variable (c : Marked.Controller (Fin n) I K) (d : Data (Fin n) I)
  (r : Cache.Rig (Fin n) I K m)
  (find : Cache.Rig.Exposed (Fin n) I K → Pulse (Marked.Answer (Fin n) I))

def search (α : I → ℤ) :
    Session (Packet (Fin n) I K) (Cache.Rig.Request (Fin n) I K)
      (Cache.Rig.Exposed (Fin n) I K) (Marked.Answer (Fin n) I) :=
  ⟨Marked.ask,⟨r.prepare,find⟩,Marked.respond c α⟩

theorem attempt (h : c.side.locate = r.locate (Platter.procedure find)) (α : I → ℤ) :
    Exact (Marked.attempt c α) (search c r find α).run := by
  have eq : Marked.attempt c α = (search c r find α).attempt := by
    unfold Marked.attempt
    rw [h]
    rfl
  rw [eq]
  exact Session.exact_run _

def make [Fintype I] (h : c.side.locate = r.locate (Platter.procedure find)) : Upper (Marked.high c d) where
  rebuild := Translation.expr (Marked.boot c)
  watch α := Translation.expr (Marked.watchProgram c α)
  batch α := Translation.trials (search c r find α) d (attempt c r find h α)

end Upper

end
end FastLDMI.Subcalls
