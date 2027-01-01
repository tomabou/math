import FastLDMI.GuardRows.Blocks
import FastLDMI.Micro.Scalar
import FastLDMI.Scan.Code.Scalar

/-! The composed matrix instructions include both address calculations and reads. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable {A : Type} [Field K] [DecidableEq K] {n m l : ℕ} {i j : A → V}

theorem micro_entry {f : A → Matrix V V K} (p : Micro.Code K n f)
    (d e : Axis V) (q : Micro.Code K m i) (w : Micro.Code K l j)
    (x : A) (r : V → Line V K) (h : view r = f x) :
    let a := read r (i x) (j x)
    a.val = f x (i x) (j x) ∧
      (p.entry d e q w).time x = p.time x + q.time x + w.time x + a.time + 3 := by
  dsimp only
  rw [read_eq,h,Pulse.cell_time,Pulse.cell_val]
  refine ⟨rfl,?_⟩
  simp only [Micro.Code.entry,Micro.Code.use,Micro.Code.atIdx,Micro.Code.binary,
    Micro.Code.time,Micro.Atom.time]
  omega

theorem scan_entry [DecidableEq V] {d : Axis V} {f : A → Scan.Data V K}
    (p : Scan.Machine.Code d K n f) (q : Scan.Machine.Code d K m i)
    (w : Scan.Machine.Code d K l j) (x : A) (r : V → Line V K) (h : view r = (f x).B) :
    let a := read r (i x) (j x)
    a.val = (f x).B (i x) (j x) ∧
      (p.entry q w).time x = p.time x + q.time x + w.time x + a.time + 3 := by
  dsimp only
  rw [read_eq,h,Pulse.cell_time,Pulse.cell_val]
  refine ⟨rfl,?_⟩
  simp only [Scan.Machine.Code.entry,Scan.Machine.Code.use,Scan.Machine.Code.atIdx,
    Scan.Machine.Code.binary,Scan.Machine.Code.time,Scan.Machine.Atom.time]
  omega

end
end FastLDMI.GuardRows
