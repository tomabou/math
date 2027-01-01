import FastLDMI.TS2.Ambient.Layout

/-!
Tabulation is a loop of scalar reads and writes. An unassigned slot is
represented by none. No operation reads the content of a blank slot.
Each pass executes the body, charges its actual cost and writes its result.
For an ambient mask or array we also eliminate the choice of numbering
from the loop body by working at the physical addresses chosen by the
caller. The lemmas apply to every numbering.
-/
open LDMI
namespace FastLDMI.Audit.Cells
open Arms.Dag Scan.Machine.Code

variable {V A : Type} [DecidableEq V]

def fill (p : V → Pulse A) : List V → Measured (V → Option A)
  | [] => ⟨fun _ => none,0⟩
  | i::l =>
    let u := p i
    let s := fill p l
    ⟨Function.update s.result i (some u.val),
      u.time + steps [.jump,.add,.read,.write]+s.time⟩

theorem fill_time (p : V → Pulse A) (l : List V) :
    (fill p l).time = visits (fun i => (p i).time) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [fill,visits];exact congrArg (_ + ·) ih

theorem fill_at (p : V → Pulse A) (l : List V) (i : V) (e : i ∈ l) :
    (fill p l).result i = some (p i).val := by
  induction l with
  | nil => cases e
  | cons j l ih =>
    by_cases b : i = j
    · subst i; simp [fill]
    rw [fill]
    exact (Function.update_of_ne b _ _).trans (ih ((List.mem_cons.mp e).resolve_left b))

def table (d : Axis V) (p : V → Pulse A) :=
  let u := fill p d.indices
  (⟨u.result,steps [.read,.read,.write,.write]+u.time⟩ : Measured (V → Option A))

theorem tab_exact (d : Axis V) (p : V → Pulse A) :
    table d p = ⟨fun i => some ((Pulse.tab d p).val i),(Pulse.tab d p).time⟩ := by
  apply congrArg₂ Measured.mk
  · exact funext fun i => fill_at p d.indices i (d.contains i)
  exact congrArg (4 + ·) (fill_time p d.indices)

theorem mask_exact (d : Axis V) (p : V → Pulse Bool) :
    table d p = ⟨fun i => some (Pulse.bit (Pulse.mask d p).val i).val,
      (Pulse.mask d p).time⟩ := by
  rw [tab_exact]
  apply congrArg₂ Measured.mk
  · ext i
    simp [Pulse.bit,Pulse.tab_val,Pulse.mask_val,Axis.mem_bits]
  rfl

open TS2
variable [Fintype V]
noncomputable section

def addresses (v : Ambient.Layout V) (p : V → Pulse A) :=
  let r := table (Strip.fin (Fintype.card V)) (Ambient.loop v p)
  (⟨r.result,r.time+steps [.write,.read]⟩ : Measured (Fin (Fintype.card V) → Option A))

omit [DecidableEq V] in
theorem array_at (v : Ambient.Layout V) (p : V → Pulse A) (i : V) :
    (addresses v p).result (v.pos i) =
      some (Pulse.read (Ambient.fill v p).val i).val ∧
    (addresses v p).time = (Ambient.fill v p).time := by
  simp only [addresses,tab_exact,Ambient.fill,Pulse.bind_val,Pulse.bind_time]
  exact ⟨rfl,rfl⟩

theorem mask_at (v : Ambient.Layout V) (p : V → Pulse Bool) (i : V) :
    (addresses v p).result (v.pos i) =
      some (Pulse.bit (Ambient.mask v p).val i).val ∧
    (addresses v p).time = (Ambient.mask v p).time := by
  simp only [addresses,mask_exact,Ambient.mask,Pulse.bind_val,Pulse.bind_time,Pulse.ref_val]
  exact ⟨by simp [Pulse.bit,Ambient.bit_at],rfl⟩

omit [DecidableEq V] in
theorem read_exact (v : Ambient.Layout V) (b : Fin (Fintype.card V) → A) (i : V) :
    Pulse.read (b ∘ v.pos) i = Pulse.read b (v.pos i) := rfl

theorem bit_exact (v : Ambient.Layout V) (s : Finset (Fin (Fintype.card V))) (i : V) :
    Pulse.bit (v.bits s) i = Pulse.bit s (v.pos i) := by
  simp [Pulse.bit,Ambient.bit_at]

end
end FastLDMI.Audit.Cells
