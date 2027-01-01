import FastLDMI.Blocking.Pipe.Scalar.ReadPath

/-! Every active ordinary column has a maximal local cursor or a maximal crossing block. The zero block cursor precisely excludes all remote hits. -/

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

abbrev Updated (w : Screen n ℓ N V W K) (P S R Z : Finset (Fin N))
    (v : Fin ℓ) (b : Keys n) (χ : CursorMap n) (x : Pulse n) :=
  Inquiry.Stable (w.slab v) (w.layout.portion v R) χ
    (Inquiry.start (w.layout.portion v P) (w.layout.portion v S) b.here
      ((w.inquiry v Z).send (Inquiry.distant (w.layout.portion v P)
        (w.layout.portion v S) b.here) b.far).value) x

variable {x₀ : Pulse n}

theorem Updated.all (e : w.Updated P S R Z lane k₀ χ x₀)
    (a : w.layout.Prefix Z R lane) (v : (w.inquiry lane Z).Answers χ)
    (g : w.Price t δ r) (b : w.Ready P S R lane k₀)
    (m : w.layout.site lane col ∈ P \ S) :
    Activation.Confirm (w.slab lane) (w.layout.portion lane R) χ x₀ col :=
  Inquiry.stable_all e (Inquiry.survey_truth (g.available _ _) v (b.admits a v))
    (w.layout.ordinary.mpr m)

theorem Updated.tight (e : w.Updated P S R Z lane k₀ χ x₀)
    (a : w.layout.Prefix Z R lane) (v : (w.inquiry lane Z).Answers χ)
    (g : w.Price t δ r) (b : w.Ready P S R lane k₀) (d : w.Good P S R)
    (m : w.layout.site lane col ∈ P \ S) :
    Tight w.layout w.table.value R lane w.table.width ⟨x₀.pos,x₀.cross⟩ col := by
  have z := e.all a v g b m
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i y
    exact e.shift.covers col i ((d.same m i).mpr y) ((b.2 col m).inside _ y)
  · intro y i h
    change _ < x₀.cross col
    rw [z.1 y]
    exact away_bound a v h
  · intro y
    obtain ⟨i,h,p⟩ := z.2 y
    exact ⟨i,(d.same m i).mp h,p⟩
  intro y
  simp only [z.1 y]
  exact away_chosen a v

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
