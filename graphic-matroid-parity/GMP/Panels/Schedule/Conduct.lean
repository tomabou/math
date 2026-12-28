import GMP.Panels.Schedule.Decoded

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit

open Colors Dispatch Stack

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)


variable (program : Trial (Aux × S))

/-- The quantified argument only describes ghost proof data for the dates.
Every call uses the same program, regardless of the chosen calendar proof. -/
theorem conduct (small : k ≤ n+1) (w : S)
    (valid : N.base.valid (h.atStart ε) w)
    (scans : ∀ P : h.Calendar, Nonempty (N.driver P).System ∧
      (N.driver P).arena.Runs program) (cap : ℕ)
    (cover : cap ≤ Capped.cap n k) :
    let out := Kernel.run program (h.scanInput ε cap w)
    h.Gives ε cap out.1 ∧ out.2 ≤ N.quote w cap := by
  obtain ⟨P,bits,r,u,setup,start,rep,layout,timing,price⟩ := h.booted ε small
  obtain ⟨⟨A⟩,runs⟩ := scans P
  obtain ⟨xs,scheduled,len,all⟩ := h.tests_schedule (N.driver P).arena rfl
  have fit := N.initial_fit rep valid
  let z := (Stack.pass program).run
    (Kernel.input (h.assets cap) (h.fitted ε bits r u) w)
  have done : (N.driver P).Completed N.first (allot n m) (h.folder ε h.blankLedger)
      (h.atStart ε) w xs cap (GMP.mask s) z := by
    unfold z
    rw [N.input_eq P]
    exact A.pass runs (x := N.first) N.initialized layout timing
      (.refl _) fit (h.emptyBag.accurate ε) scheduled len _ _ (by
        change cap ≤ Capped.cap n k - 0
        exact cover)
  have eq := Kernel.evaluation program (A := h.assets cap) (w := w)
    (show Commit.boot (h.frozenInput ε) = (h.fitted ε bits r u,setup) from start)
    (show (Stack.pass program).run _ = (z.1,z.2) from rfl)
  dsimp only [scanInput]
  rw [eq]
  exact N.decoded P w price len all done

end Numeric

end GMP.Panels.FrozenChart

