import GMP.Common.Listed
import GMP.Common.Gate

namespace GMP.Panels.Charted

open GMP.Search GMP.Graphic UMP.HI UMP.HI.Config GMP.Search.Ordered.Input
open GMP.Search.Change (Action PhysicalMap)

variable {n m k : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {t w : State (Node n m) Bit} {p q : Change.PhysicalMap n m}
  {x y z : Node n m} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool}

theorem registered (run : Change.Lineage A s t p) : Registered t p := by
  induction run with
  | start =>
    intro z lab _
    exact ⟨0,by simpa [GMP.Search.Ordered.Input.initial,Config.start,VL.init] using lab⟩
  | plain prev ok old disc post ih =>
    apply ih.step ok (.discover disc false) (fun _ _ => rfl)
    intro z mz _
    exact decide_eq_true (List.mem_singleton.mp mz)
  | both prev ok old disc post ih =>
    apply ih.step ok (.discover disc true) (disc.insertion.advance old).fixed
    intro z mz nz
    have ne := nonzero_patch disc.insertion.ok nz
    rcases List.mem_cons.mp mz with good|tail
    · exact decide_eq_true good
    exact ((List.mem_singleton.mp ((List.mem_cons.mp tail).resolve_left ne.1)) |>
      ne.2).elim
  | reuse prev ok old scan found diff post ih =>
    exact ih.step ok (.reuse scan found diff) (fun _ _ => rfl)
      (fun z _ _ => Roll.Upper.active_zero z)
  | insert prev ok old scan found arm post ih =>
    have ins := Physical.arm (Change.bank A s) scan found arm
    apply ih.step ok (.insert scan found arm) (ins.advance old).fixed
    intro z _ nz
    exact (Roll.Upper.active_id ..).mpr (nonzero_patch ins.ok nz)

end GMP.Panels.Charted

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

theorem direct_listed (run : Change.Lineage G.matrix s t h.code)
    (hi : i < h.family.size) (mx : x ∈ h.members i) (active : (h.code x).1 ≠ none) :
    t.Listed x :=
  Charted.registered run x (h.walls.marked _ (h.frame.date.member hi) _ mx) active

end GMP.Panels.FrozenChart
