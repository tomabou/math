import FastLDMI.Blocking.Pipe.Scalar.ScreenLaws

/-! The remote cursor is maximal and has a witness when positive. A valid old remote cap suffices for the preexisting jobs. -/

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

theorem away_hit (a : w.layout.Prefix Z R lane)
    (v : (w.inquiry lane Z).Answers χ) (j : Fin n) :
    χ j ≠ 0 ↔ ∃ i, away w.layout w.table.value R lane j i := by
  rw [v.nonzero j]
  unfold Layout.Prefix at a
  simp only [inquiry,Inquiry.slot,decide_eq_true_eq,a,away,and_assoc]
  rfl

theorem away_bound (a : w.layout.Prefix Z R lane)
    (v : (w.inquiry lane Z).Answers χ)
    (d : away w.layout w.table.value R lane col i') :
    chunkIndex w.table.width i' < χ col :=
  (v col).1 _ ((remote a col).mpr ⟨i',rfl,d⟩)

theorem away_chosen (a : w.layout.Prefix Z R lane)
    (v : (w.inquiry lane Z).Answers χ) (d : χ col ≠ 0) :
    ∃ i, away w.layout w.table.value R lane col i ∧ χ col = chunkIndex w.table.width i + 1 := by
  obtain ⟨i,e,y⟩ := (remote a col).mp ((v col).2.resolve_left d)
  exact ⟨i,y,by omega⟩

theorem Ready.admits (b : w.Ready P S R lane k₀) (a : w.layout.Prefix Z R lane)
    (v : (w.inquiry lane Z).Answers χ) :
    (w.inquiry lane Z).Admissible (w.layout.portion lane P) (w.layout.portion lane S)
      k₀.here k₀.far χ := by
  intro j d
  obtain ⟨m,y⟩ := mem_filter.mp d
  refine ⟨?_,b.1.remoteBound j y⟩
  by_cases t : χ j = 0
  · rw [t];exact Nat.zero_le _
  obtain ⟨i,e,g⟩ := away_chosen a v t
  have z := (b.2 j (w.layout.ordinary.mp m)).outside y i e
  omega

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
