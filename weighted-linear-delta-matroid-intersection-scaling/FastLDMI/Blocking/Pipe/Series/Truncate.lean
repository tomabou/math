import FastLDMI.Blocking.Pipe.Series.Crop

/-! If all tickets fail the trimmed archive remains ready with no extra wall or cursor credit. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c h j i r q z ℓ C G L M : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Numeric.Rates x C d)
  (t : z₀.Certified x a.shape C (current z₀) y₀ out₀)
include s g a t

theorem truncated (f : Fence c₀ z₀ H₀ F₀) (e : out₀.winner = none) :
    Ready (truncate y₀.value z₀.sources H₀).value a.shape (cropped z₀ out₀ H₀ F₀) ∧
    z₀.volume (current z₀) out₀ + (cropped z₀ out₀ H₀ F₀).frame.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  have v : (frame z₀ (current z₀)).Change out₀ (cropped z₀ out₀ H₀ F₀).frame ∅ 0 :=
    .crop e (Active.crop s.paths f.cut)
  have h : H₀ \ z₀.sources ⊆ z₀.avail \ z₀.sources := sdiff_subset_sdiff f.cut.sub Subset.rfl
  refine ⟨?_,s.balance g a t v⟩
  refine ⟨?_,?_,(v.solved (s.valid g a t) t.solved).1,Active.crop_paths s.paths f.cut,
    s.secure g a t ?_,s.depth g a t,?_,?_⟩
  · simp only [truncate,meet_eq,subtract_eq,t.reached];rfl
  · simp only [truncate,meet_eq,subtract_eq,t.reached,t.colors,palette_value];rfl
  · exact fun j u => ⟨h u,fun i r n => ⟨i,(mem_inter.mp r).1,le_rfl,n⟩⟩
  · exact fun j u i r => s.read g a t j (h u) i (mem_inter.mp r).1
  exact fun j u i r => s.unlit g a t j (h u) i (f.future r) (f.order j (mem_sdiff.mp u).1 i r)

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
