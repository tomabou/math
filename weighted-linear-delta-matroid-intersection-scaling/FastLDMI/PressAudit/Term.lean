import FastLDMI.PressAudit.Circuit
import FastLDMI.Global.Press.Patch

/-! Unshifted source references at both non-delivery consumers. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [Field K]

/-- The array length and pointer are available when the unshifted
source is opened. A single term then takes exactly three events for
the guarded source access, including both the comparison and branch. -/
def term (z : Cells K) (i : V) (w : Heavy.Band V K) := do
  let f ← charge (Pulse.ref w.coeff)
  let u ← charge (Pulse.read f i)
  let j ← charge (Pulse.ref w.key)
  let v ← events (bounded z j)
  charge (Pulse.fmul u v)

theorem term_ok (z : Cells K) (i : V) (w : Heavy.Band V K) :
    term z i w = charge (Press.addTerm (wide z) i w) := by
  simp only [term,bounded_ok]
  rfl

def sparse (l : List (Heavy.Band V K)) (z : Cells K) (i : V) :=
  roll l (term z i) 0 (fun a b => charge (Pulse.fadd a b))

theorem sparse_ok (l : List (Heavy.Band V K)) (z : Cells K) (i : V) :
    sparse l z i = charge (Press.sparse l (wide z) i) := by
  rw [sparse,funext (term_ok z i)]
  exact roll_charge _ _ _ _

def allTerms (m : Heavy.Machine V K) (z : Cells K) (i : V) := do
  let b ← charge (Pulse.ref m.bands)
  sparse b z i

theorem allTerms_ok (m : Heavy.Machine V K) (z : Cells K) (i : V) :
    allTerms m z i = charge (Press.addAll m (wide z) i) := by
  simp only [allTerms,sparse_ok]
  rfl

/-- The pointer and its length are prebound by the two loads already
available when opening the source, before the sparse loop. -/
def openRow (s : Input V K) : Evaluation (Cells K) :=
  let r := s.2
  ⟨⟨r.n,r.row⟩,[.load,.load]⟩

theorem openRow_ok (s : Input V K) :
    denotes wide (events (openRow s)) = charge (Pulse.snd (signal s)) := rfl

variable [DecidableEq V] [DecidableEq H] [DecidableEq K]

def direct (c : Program V H K) (x : V → K) :=
  c.run fun i => charge (Pulse.read x i)

theorem direct_ok {c : Program V H K} {m : Heavy.Machine V K}
    (h : Operates c m) (x : V → K) :
    denotes signal (direct c x) = charge (m.up x) :=
  h _ x (fun _ => rfl)

end
end FastLDMI.PressAudit
