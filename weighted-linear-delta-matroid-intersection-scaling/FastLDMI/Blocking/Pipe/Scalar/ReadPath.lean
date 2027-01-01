import FastLDMI.Blocking.Pipe.Scalar.RemoteWitness

/-! Split every predecessor of an active ordinary column into the earlier processed blocks or its own block. The live DAG order excludes every later block. -/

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

theorem Good.split (d : w.Good P S R) (v : w.layout.site lane col ∈ P \ S) :
    w.layout.site lane col ∈ R ↔
      (∃ i, away w.layout w.table.value R lane col i) ∨
      ∃ i, home w.layout w.table.value R lane col i := by
  rw [d.paths.2.2.1 _ v]
  constructor
  · rintro ⟨i,e,y⟩
    have h := w.layout.earlier (d.paths.2.2.2 _ v _ e y)
    rw [w.layout.block_site] at h
    rcases h.eq_or_lt with l|l
    · right
      refine ⟨w.layout.index i,?_⟩
      rw [home,←l,w.layout.site_pair,l]
      exact ⟨e,y⟩
    exact Or.inl ⟨i,e,l,y⟩
  rintro (⟨i,e,_,y⟩|⟨i,e,y⟩)
  · exact ⟨i,e,y⟩
  exact ⟨_,e,y⟩

theorem Good.ground (d : w.Good P S R) (b : w.Ready P S R lane k₀)
    (a : w.layout.Prefix Z R lane) (v : (w.inquiry lane Z).Answers χ) :
    Inquiry.Ground (w.slab lane) (w.layout.portion lane R) χ
      (w.layout.portion lane P) (w.layout.portion lane S) k₀.here := by
  refine ⟨b.1.localBound,?_,?_,?_⟩
  · exact fun i m => w.layout.portion_mem.mpr (d.paths.1 (w.layout.portion_mem.mp m))
  · exact fun i m => w.layout.portion_mem.mpr (d.paths.2.1 (w.layout.portion_mem.mp m))
  intro j m
  have q := w.layout.ordinary.mp m
  rw [w.layout.portion_mem,d.split q,Reaches,away_hit a v]
  refine or_congr Iff.rfl (exists_congr (fun i => ?_))
  rw [d.same q]
  exact ⟨fun e => ⟨e,(b.2 _ q).inside _ e⟩,And.left⟩

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
