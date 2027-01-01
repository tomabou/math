import FastLDMI.PressAudit.Cost

/-! Track a pair of handles in the package passed from the gather to the archive builder. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

/-- Specification for a concrete implementation carrying extra state.
The map describes what must be stored and is never run by the program. -/
def Gives (f : A → B) (p : Count B) (q : Pulse A) :=
  p.value = f q.val ∧ p.cost = q.time

namespace Gives

theorem link {X Y : Type} {p : Count X} {q : Pulse Y}
    {f : A → B} {g : Y → X} {u : X → Count B} {v : Y → Pulse A}
    (h : Gives g p q) (k : ∀ y, Gives f (u (g y)) (v y)) :
    Gives f (p >>= u) (q >>= v) := by
  change (u p.value).value = f (v q.val).val ∧
    p.cost+1+(u p.value).cost = q.time+1+(v q.val).time
  rw [h.1,h.2,(k q.val).1,(k q.val).2]
  exact ⟨rfl,rfl⟩

theorem same {X : Type} {f : A → B} (p : Pulse X) {u : X → Count B} {v : X → Pulse A}
    (k : ∀ x, Gives f (u x) (v x)) :
    Gives f (charge p >>= u) (p >>= v) :=
  link (g := id) ⟨rfl,rfl⟩ k

end Gives

end
end FastLDMI.PressAudit
