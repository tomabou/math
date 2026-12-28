import GMP.Panels.Depth
import UMP.HIShellContracts

/-!
# The concrete recorded search

The table, partition, start levels and cofactor maps below are those of
a single actual log returned by the deterministic UMP schedule. A wiring
can be checked entry by entry without an exchange oracle.
-/

namespace GMP.Panels.Shell

open UMP UMP.HI UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open Face.Stair Program GMP.Certificate
open scoped symmDiff
set_option synthInstance.maxSize 8192

variable {m r N j n : ℕ} {s : UMP.Selection m} {A : PairMatrix Bit r m}
  {Z W : Finset (Fin r)} {t : State (Node m r N) Bit}
  {T : Stored.Packed Bit s Z} {k : ℕ} {x y : Node m r N}
  {seq : List (Step2 (Node m r N))} {ds : List ℕ} {a : Matrices n ds}
  {ps : List (Pick n ds)}

/-- Apply the determinant decoder directly to a recorded positive hit. -/
theorem recorded (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*m ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,seq) j x y)
    (Q : UMP.Selection m) (sub : W ⊆ Z)
    (w : Display (size (groupOf s Z t j) Q) (Node m r N ⊕ Node m r N → Bit))
    (last : Terminal (groupOf s Z t j) (groupColumn s Z t j (seq.map Step2.pivot)) Q w)
    (wire : let c := scheduleLog_contacts h good bound hit
            let B := (ports c).matrix (gradedForm s Z t j (seq.map Step2.pivot))
            (packet n ds a ps).Wiring j
              (levels (ports c).start (2*j+1) (size (groupOf s Z t j) Q) (Z \ W))
              (selected B (Z \ W) w))
    (regular : Cumulative n ds a ps) : Exchange h (s ∆ Q) W ps.length (2*j+1) := by
  obtain ⟨contract,law,tight,_⟩ := scheduleLog_contracts h good bound hit
  exact decode (g := groupOf s Z t j) (x := groupColumn s Z t j (seq.map Step2.pivot))
    (a := a) (ps := ps) (Q := Q) (w := w) contract law tight sub rfl last wire regular

end GMP.Panels.Shell
