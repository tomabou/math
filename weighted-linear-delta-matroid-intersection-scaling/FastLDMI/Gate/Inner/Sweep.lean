import FastLDMI.Gate.Inner.Callers
import FastLDMI.Gate.Inner.Mesh
import FastLDMI.TS2.Refill.Query

/-! # The projected strip arguments used by both Oracle.run and Refill.find -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.Inner
open Polar Arms TS2
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3200
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B : Matrix V V K} {d : Axis V} {X : Site V K}
  {f : V → K} {k m n N : ℕ}

variable [DecidableEq K] [Fintype I] [DecidableEq I]
  {p : Strip.Rig I V} {U : I → Finset V}

open Bundle Global.Finder
open TS2.Recursive (Labels)

structure AtSweep (p : Strip.Rig I V) (h : V → V) (B : Matrix V V K)
    (U : I → Finset V) (f : V → K) : Prop where
  clean : Clean h B univ
  size : p.n ≤ 2^p.l
  ready : Returns (Strip.procedure p h B U) univ


theorem swept (g : p.Good) (c : Clean h B univ) (U : I → Finset V) (f : V → K) :
    AtSweep p h B U f :=
  ⟨c,g.size,solve p g.size c U⟩

variable {r : Strip.Rig (Fin n) (Labels m)} {s : Slots (Fin m)}
  {A : Matrix (Fin m) (Fin m) K} {b : Fin m → K}

theorem gather (g : r.Good) (v : s.Total A b)
    (Q : Fin n → Finset (Labels m)) :
    let z := (Oracle.duplicate r.u s.hub A b).val
    AtSweep r (Oracle.plain r.u).val (Pulse.fst z).val Q (Pulse.snd z).val := by
  simp only [Oracle.duplicate_val,Oracle.plain_val,Pulse.fst,Pulse.snd]
  exact swept g (Oracle.clean (Projection.legal v)) Q _

/-- The ask operation may use a weighted logger or an ordinary survey.
The strip computation terminates on its output in either case. -/
theorem oracle (g : r.Good) (v : s.Total A b)
    (t : Oracle.Ask m n K) (w : Fin m → ℕ) :
    let z := (Oracle.duplicate r.u s.hub A b).val
    let M := (Pulse.fst z).val
    let c := (Pulse.snd z).val
    AtSweep r (Oracle.plain r.u).val M (t M c w).val c :=
  gather g v _

theorem refill {p : Strip.Rig (Fin m) (Labels m)} (g : p.Good)
    (v : s.Total A b) (D : Finset (Fin m)) :
    let z := (Oracle.duplicate p.u s.hub A b).val
    AtSweep p (Oracle.plain p.u).val (Pulse.fst z).val (Refill.query p D).val (Pulse.snd z).val :=
  gather g v _

theorem flat (g : p.Good) (c : Clean h B univ) (f : V → K) :
    Reached p h B f ∧ AtSweep p h B (Flat.query p h B f).val f :=
  ⟨reach g c f,swept g c _ f⟩

end
end FastLDMI.Gate.Inner
