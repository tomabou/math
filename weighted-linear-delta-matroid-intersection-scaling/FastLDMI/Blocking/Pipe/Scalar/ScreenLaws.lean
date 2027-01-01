import FastLDMI.Blocking.Pipe.Scalar.Indicators

/-! For an exact processed prefix, diagonal hits read true local entries and survey hits read exactly the earlier surviving rows. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {k₀ k₁ : Keys n} {w : Screen n ℓ N V W K}

namespace Screen

def Ready (w : Screen n ℓ N V W K) (P S R : Finset (Fin N))
    (v : Fin ℓ) (k : Keys n) :=
  Bounded w.steps k ∧ ∀ j, w.layout.site v j ∈ P \ S →
    Ceiling w.layout w.table.value R v w.table.width k j

def Resolved (w : Screen n ℓ N V W K) (P S R : Finset (Fin N))
    (v : Fin ℓ) (k : Keys n) :=
  Bounded w.steps k ∧ ∀ j, w.layout.site v j ∈ P \ S →
    Tight w.layout w.table.value R v w.table.width k j

theorem Price.available (a : w.Price t δ r) (lane : Fin ℓ) (Z : Finset (Fin N)) :
    (w.inquiry lane Z).Available t δ :=
  ⟨⟨a.cost.rule,a.cost.grouped,a.cost.large,a.cost.rank⟩,a.enough,a.steps⟩

theorem Price.price (a : w.Price t δ r) (lane : Fin ℓ) (Z : Finset (Fin N)) :
    (w.inquiry lane Z).ScaleOK t r := ⟨w.layout.positive,a.scale⟩

theorem Price.lengths (a : w.Price t δ r) (lane : Fin ℓ) : (w.slab lane).shallow r :=
  fun i => a.shallow _

theorem Good.same (a : w.Good P S R) (m : w.layout.site lane col ∈ P \ S) (i : Fin n) :
    (w.slab lane).yes (w.layout.portion lane R) col i ↔
      home w.layout w.table.value R lane col i := by
  rw [Activation.Readout.yes,Layout.portion_mem,home]
  refine and_congr_right (fun y => ?_)
  have g : (w.slab lane).cell col i = w.table.value (w.layout.site lane col)
      (w.layout.site lane i) := a.diagonal _ m _ y (by simp [slab])
  rw [g]

theorem remote (a : w.layout.Prefix Z R lane) (j : Fin n) :
    Pointer.hit w.table.width w.table.value (w.inquiry lane Z).table.active k
       (w.layout.site lane j) ↔
    ∃ i, chunkIndex w.table.width i = k ∧ away w.layout w.table.value R lane j i := by
  unfold Pointer.hit
  refine exists_congr (fun i => and_congr_right (fun _ => ?_))
  simp only [inquiry,decide_eq_true_eq,a i,away,and_assoc]

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
