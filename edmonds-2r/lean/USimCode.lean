import UAux

/-! # Controller for simulation over the base field

The virtual tape has one array entry per auxiliary scalar. Each entry
stores two blocks of base-field addresses. This buffer is separate from
the physical tape, which also contains all the scalar temporaries used
by the simulation. The continuation receives the virtual address.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

variable {F α : Type} {b : ℕ}

namespace Job

def buffered (buf : Array (Representation b)) : Slot → Representation b
  | .zero => Representation.zero b
  | .one => Representation.one b
  | .cell i => buf[i]?.getD (Representation.zero b)

/-- A lookup costs one visit even for a literal zero or one. -/
def readSim (buf : Array (Representation b)) (a : Slot) : Job (Representation b) := do
  let _ ← visit
  pure (buffered buf a)

/-- One virtual arithmetic gate appends one representation. A successful
test resumes the corresponding continuation with the same virtual tape. -/
def simulate : Job α → Array (Representation b) → Job α
  | .ret a, _ => pure a
  | .gate op a d k, buf => do
    let x ← readSim buf a
    let y ← readSim buf d
    let z ← auxGate op x y
    let _ ← visit
    simulate (k (.cell buf.size)) (buf.push z)
  | .test a k, buf => do
    let x ← readSim buf a
    let ans ← auxTest x
    let _ ← visit
    simulate (k ans) buf
  | .advance k, buf => do
    let _ ← visit
    simulate (k ()) buf

/-- Tabulate input addresses in their original order and append the
new indeterminate at the last virtual address. -/
def initSim (b n : ℕ) : Job (Array (Representation b)) := do
  let inputs ← build (fun i : Fin n => pure (Representation.constant b (.cell i.val))) n le_rfl
  let all ← save inputs (Representation.gen b)
  pure all.toArray

def runAux (b n : ℕ) (p : Job α) : Job α := do
  let buf ← initSim b n
  simulate p buf

end Job

variable [Field F] {s t : Tape F} {virt : Tape (Aux F)} {buf : Array (Representation b)}

/-- Equal address spaces and correct values for every virtual input
and gate result. The invariant excludes out-of-range memory reads. -/
structure Sim (s : Tape F) (buf : Array (Representation b)) (virt : Tape (Aux F)) : Prop where
  size : buf.size = virt.data.size
  cell : ∀ i, i < virt.data.size → s.Rep (Job.buffered buf (.cell i)) (virt.read (.cell i))

namespace Sim

theorem use (h : Sim s buf virt) (st : s ≤ t) : Sim t buf virt :=
  ⟨h.size,fun i hi => (h.cell i hi).use st⟩

theorem lookup (h : Sim s buf virt) {a : Slot} (valid : virt.valid a) :
    s.Rep (Job.buffered buf a) (virt.read a) := by
  cases a with
  | zero => exact Tape.Rep.zero s b
  | one => exact Tape.Rep.one s b
  | cell i => exact h.cell i valid

theorem next (h : Sim s buf virt) : Slot.cell buf.size = virt.next := by
  rw [h.size,Tape.next]

theorem push (h : Sim s buf virt) {z : Representation b} {x : Aux F}
    (rep : s.Rep z x) : Sim s (buf.push z) (virt.push x) := by
  refine ⟨by simp only [Tape.push,Array.size_push,h.size],?_⟩
  intro i hi
  simp only [Tape.push,Array.size_push] at hi
  simp only [Job.buffered,Tape.read,Tape.push,Array.getElem?_push,h.size]
  by_cases eq : i = virt.data.size
  · rw [if_pos eq,if_pos eq]
    exact rep
  · rw [if_neg eq,if_neg eq]
    exact h.cell i (by omega)

end Sim
end SymbolicRank.Uniform
