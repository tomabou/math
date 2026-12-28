import GMP.Panels.Schedule.PassBound
import GMP.Panels.Schedule.Preprocessing
import GMP.Panels.Schedule.Conduct
import GMP.Panels.Schedule.Access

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

open GMP.Cost GMP.Reduction.ArrayCode Kernel


open Colors Dispatch Stack

variable {ε : Bool} {S U : Type} {D : Dispatch.Service S}
  {r : Kernel.Params} {b₀ : Routine Bit (U × Kernel.Pre) S}
  {p₀ : Trial (Aux × S)} {price : ℕ}

def Approved (_h : FrozenChart G s t k a) (ε : Bool) (r : Kernel.Params) (price : ℕ) (z : Run Kernel.Answer) : Prop :=
  ∃ o : GMP.Driver.Outcome m,
    GMP.Driver.TableLaw G.matrix (if ε then 1 else 2*k+1) r.2.1 k s o ∧
      z.1 = (GMP.mask o.chosen,o.entry.full) ∧ z.2 ≤ price

theorem compile_at {u : U} {L : GMP.Trail.Library}
    (first : (Kernel.prepare (h.feed ε r)).1 = ((h.assets r.2.1,h.frozenInput ε),h.pre ε r L))
    (paid : (Kernel.prepare (h.feed ε r)).2 ≤ price)
    (N : h.Numeric ε D) {w : S}
    (second : (b₀.run (u,h.pre ε r L)).1 = w)
    (correct : N.ValidOutput r.2.1 w (Kernel.run p₀ (h.scanInput ε r.2.1 w))) :
    h.Approved ε r (price+(b₀.run (u,h.pre ε r L)).2+N.quote w r.2.1+2)
      ((Kernel.compile b₀ p₀).run (u,h.feed ε r)) := by
  obtain ⟨o,law,result,fee⟩ := correct
  exact ⟨o,law,execute_sound (q := Kernel.run p₀) first paid second result fee⟩

end GMP.Panels.FrozenChart
