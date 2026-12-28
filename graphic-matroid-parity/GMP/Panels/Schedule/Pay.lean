import GMP.Panels.Schedule.Issue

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

def funds (c n m : ℕ) :=
  c*(1+GMP.Tree.capacity n m)*(1+GMP.Time.width (GMP.Tree.capacity n m))

def Allowance (c : ℕ) := ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    (h : FrozenChart G s t k a), Change.Lineage G.matrix s t h.code →
    ∀ ε (r : Kernel.Params), r.1 = 2*k+1 →
    ∃ L, GMP.Trail.Valid h L ∧
      (Kernel.prepare (h.feed ε r)).1 = ((h.assets r.2.1,h.frozenInput ε),h.pre ε r L) ∧
      (Kernel.prepare (h.feed ε r)).2 ≤ funds c n m

theorem allowance_exists : ∃ c, Allowance c := prepare_specification

variable {ε : Bool} {S U : Type} {D : Dispatch.Service S}
  {r : Kernel.Params} {b₀ : Routine Bit (U × Kernel.Pre) S}
  {p₀ : Trial (Aux × S)} {price c : ℕ} {u : U}

theorem compile_sound (ok : Allowance c)
    (line : Change.Lineage G.matrix s t h.code) (length : r.1 = 2*k+1)
    (issue : ∀ L, GMP.Trail.Valid h L → ∃ (N : h.Numeric ε D) (w : S),
      (b₀.run (u,h.pre ε r L)).1 = w ∧
      N.ValidOutput r.2.1 w (Kernel.run p₀ (h.scanInput ε r.2.1 w)) ∧
      (b₀.run (u,h.pre ε r L)).2+N.quote w r.2.1 ≤ price) :
    h.Approved ε r (funds c n m+price+2)
      ((Kernel.compile b₀ p₀).run (u,h.feed ε r)) := by
  obtain ⟨L,valid,first,paid⟩ := ok h line ε r length
  obtain ⟨N,w,second,correct,fee⟩ := issue L valid
  obtain ⟨o,law,result,bound⟩ := h.compile_at first paid N second correct
  exact ⟨o,law,result,bound.trans (by omega)⟩

end GMP.Panels.FrozenChart

