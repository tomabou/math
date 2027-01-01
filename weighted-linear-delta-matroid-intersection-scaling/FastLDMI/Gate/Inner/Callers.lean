import FastLDMI.Gate.Inner.Entries
import FastLDMI.TS2.Oracle.Request
import FastLDMI.TS2.Transfer.Survey

/-! # The two callers of the flat site builder -/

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

structure Reached (p : Strip.Rig I V) (h : V → V) (B : Matrix V V K) (f : V → K) : Prop where
  clean : Clean h B univ
  size : p.n ≤ 2^p.l
  sites : Entries p.u h B p.l f


theorem reach (g : p.Good) (c : Clean h B univ) (f : V → K) : Reached p h B f :=
  ⟨c,g.size,entries p.u f c ((Strip.dimension p.α).le.trans g.size)⟩

theorem light {p : Strip.Rig (Fin n) (Recursive.Labels m)} {A : Recursive.PairTable m K}
    (g : p.Good) (w : Recursive.Legal A) (α : Recursive.Labels m → K) :
    Reached p (Oracle.plain p.u).val A α := by
  rw [Oracle.plain_val]
  exact reach g (Oracle.clean w) α

theorem transfer {p : Strip.Rig I (V ⊕ V)} {s : Slots V}
    (g : p.Good) (v : s.Pure B) (u : s.usable = univ) (j : V) :
    let r := (Pulse.read B j).val
    let h := (Transfer.family p.u).val
    let e := (Pulse.tab p.u (Transfer.pointer s.hub)).val
    Reached p h (Projection.clip p.u e B).val (Projection.pull p.u e r).val := by
  have w : (Pulse.tab p.u (Transfer.pointer s.hub)).val = Star.pointer s.hub := by
    simp only [Pulse.tab_val,Transfer.pointer_val]
  simp only [Transfer.family_val,w]
  exact reach g (Transfer.clean v u) _

end
end FastLDMI.Gate.Inner
