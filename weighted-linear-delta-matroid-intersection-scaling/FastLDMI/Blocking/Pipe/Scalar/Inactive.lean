import FastLDMI.Blocking.Pipe.Scalar.ReadSuccess

/-! Outside the ordinary active set no entry is changed. Thus every stored cursor still fits the declared dimensions. -/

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

variable {x₀ : Pulse n}

theorem Updated.untouched (e : w.Updated P S R Z lane k₀ χ x₀)
    (g : w.Price t δ r) (m : w.layout.site lane col ∉ P \ S) :
    x₀.pos col = k₀.here col ∧ x₀.cross col = k₀.far col := by
  have u : col ∉ w.layout.portion lane P \ w.layout.portion lane S :=
    mt w.layout.ordinary.mp m
  have t := e.shift.same col (fun h => u (mem_filter.mp h).1)
  exact ⟨t.2.2.1.symm,t.2.2.2.symm.trans
    (Inquiry.send_outside (g.available _ _) (fun h => u (mem_filter.mp h).1))⟩

theorem Updated.bounded (e : w.Updated P S R Z lane k₀ χ x₀)
    (a : w.layout.Prefix Z R lane) (v : (w.inquiry lane Z).Answers χ)
    (g : w.Price t δ r) (b : w.Ready P S R lane k₀) :
    Bounded w.steps ⟨x₀.pos,x₀.cross⟩ := by
  refine ⟨fun i => (e.shift.lower i).trans (b.1.localBound i),?_⟩
  intro i
  change x₀.pos i = 0 → x₀.cross i ≤ _
  by_cases h : w.layout.site lane i ∈ P \ S
  · intro y
    rw [(e.all a v g b h).1 y]
    exact v.cap (g.available _ _) i
  obtain ⟨r,t⟩ := e.untouched g h
  rw [r,t]
  exact b.1.remoteBound _

theorem Updated.resolved (e : w.Updated P S R Z lane k₀ χ x₀)
    (a : w.layout.Prefix Z R lane) (v : (w.inquiry lane Z).Answers χ)
    (g : w.Price t δ r) (b : w.Ready P S R lane k₀) (d : w.Good P S R) :
    w.Resolved P S R lane ⟨x₀.pos,x₀.cross⟩ :=
  ⟨e.bounded a v g b,fun _ m => e.tight a v g b d m⟩

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
