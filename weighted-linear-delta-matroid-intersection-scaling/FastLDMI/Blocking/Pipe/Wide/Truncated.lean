import FastLDMI.Blocking.Pipe.Wide.Records

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open Mosaic Archive BandInput
variable {m₀ : Archive.State d K} {c₀ : Archive.Context d K}
    {z₀ : BandInput d V W D K} {x : Tools} {ω : Swift.Reader}
    {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d} {r₀ : Claim d D} {E₀ : Numeric.Table d.capacity K}
    {j₀ : Shift d V W K} {ℓ₀ : Local d K}
variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

theorem Session.truncated (f : Fence c₀ z₀ H₀ F₀) (e : out₀.winner = none) :
    Ready (truncate y₀.value z₀.sources H₀).value bal (cropped z₀ out₀ H₀ F₀) ∧
    z₀.volume (current z₀) out₀ + (cropped z₀ out₀ H₀ F₀).frame.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  have r : (frame z₀ (current z₀)).Change out₀ (cropped z₀ out₀ H₀ F₀).frame ∅ 0 :=
    .crop e (Active.crop v.arrival.paths f.cut)
  have h : H₀ \ z₀.sources ⊆ z₀.avail \ z₀.sources := sdiff_subset_sdiff f.cut.sub Subset.rfl
  refine ⟨?_,v.balance r⟩
  refine ⟨?_,?_,(r.solved v.valid v.certified.solved).1,Active.crop_paths v.arrival.paths f.cut,
    v.secure ?_,Diagonal.shallow v.zero _,?_,?_⟩
  · simp only [truncate,meet_eq,subtract_eq,v.certified.reached];rfl
  · simp only [truncate,meet_eq,subtract_eq,v.certified.reached,v.certified.colors,palette_value];rfl
  · exact fun j u => ⟨h u,fun i p n => ⟨i,(mem_inter.mp p).1,le_rfl,n⟩⟩
  · exact fun j u i p => v.read j (h u) i (mem_inter.mp p).1
  exact fun j u i p => v.unlit j (h u) i (f.future p) (f.order j (mem_sdiff.mp u).1 i p)


end
end FastLDMI.Blocking.Tree.Tier.Wide
