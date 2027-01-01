import FastLDMI.Blocking.Pipe.Wide.Cold
import FastLDMI.Blocking.Pipe.Series.Admissions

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
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

open Archive
theorem admitted (v : Arrival m₀ c₀ u) (g : Archive.Ready m₀ bal c₀)
    (a : Covers x d k c t) (e : u.table.pending.length ≤ k) (b : Wall.height m₀.cache 0) :
    Wide.Admitted x bal u (current u) k := by
  have f : Feed u bal (current u) k := ⟨v.eligible g,e,by rwa [v.cache]⟩
  have q := f.price a
  have w := f.good a
  refine ⟨f,?_,v.paint g⟩
  rw [v.pages]
  rcases g.recorded with r|⟨V',W',u',P,S,R,p,j,r,y,l⟩
  · rw [r,Screen.ReadyFor]
    change (source x bal u).Cover _ _ _ (Screen.reload (standard bal) d.successes _ (blank d))
    rw [blank_reload]
    exact Screen.blank_cover q w
  let s : Screen.Change u' P S R (source x bal u) u.avail u.sources (current u) u.ids.toFinset := by
    refine ⟨p,j,?_⟩
    intro j m n
    obtain ⟨f,h'⟩ := v.converse g j m n
    obtain ⟨l,z⟩ := l j f
    refine ⟨l,?_⟩
    intro i d₀ j₀
    obtain ⟨i',a₀,k₀,v₀⟩ := h' i d₀ j₀
    obtain ⟨i'',a₁,k₁,v₁⟩ := z i' a₀ v₀
    exact ⟨i'',a₁,k₀.trans k₁,v₁⟩
  exact s.restore r y w q


end
end FastLDMI.Blocking.Tree.Tier.Wide
