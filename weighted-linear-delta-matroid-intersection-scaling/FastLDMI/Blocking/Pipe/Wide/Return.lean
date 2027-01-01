import FastLDMI.Blocking.Pipe.Wide.Survivors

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
  {n k c t C : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open Mosaic Archive BandInput
variable {m₀ : Archive.State d K} {c₀ : Archive.Context d K}
    {z₀ : BandInput d V W D K} {x : Tools} {ω : Swift.Reader}
    {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d} {r₀ : Claim d D} {E₀ : Numeric.Table d.capacity K}
    {j₀ : Shift d V W K} {ℓ₀ : Local d K}
variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

theorem Session.admit (w : WonAt z₀ r₀ P₀) (f : Fence c₀ z₀ H₀ F₀) (b : j₀.MayFollow z₀ r₀ P₀ H₀)
    (win : Grant z₀ out₀ r₀ P₀) (m : Wall.height ℓ₀ 0)
    (e₀ : j₀.table.pending.length ≤ k)
    (fix : ∀ E, Route.Dual z₀.raw z₀.sources P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) E →
      ∀ i ∈ j₀.unused, Live z₀.raw E z₀.sources H₀ P₀ i → ∀ j ∈ j₀.unused \ z₀.sources,
      (standard bal).block i = (standard bal).block j →
        Wall.cell (standard bal) y₀.value.cache j i = z₀.raw j i →
        Wall.cell (standard bal) ℓ₀ j i = j₀.raw j i)
    (late : ∀ i ∈ F₀, i ∉ j₀.unused → ∀ j ∈ j₀.unused \ z₀.sources,
      (standard bal).block i = (standard bal).block j →
        Wall.cell (standard bal) ℓ₀ j i =
          Wall.cell (standard bal) y₀.value.cache j i) :
    ∃ R, Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ bal x k R := by
  obtain ⟨E,du⟩ := Route.Works.dual v.arrival.upper w.2.1
  let R := Active.survivors z₀.raw E z₀.sources H₀ P₀ j₀.unused
  have y := b.2 _ du
  have u := y.old.trans sdiff_subset
  have z := v.fresh_paid w f b du win
  have V₀ := (z.choose_spec.solved v.valid v.certified.solved).1
  have f₀ : (j₀.next z₀ y₀.value out₀ P₀ ℓ₀).Eligible bal R := by
    refine ⟨⟨b.1,Diagonal.shallow m _, Nat.zero_le _,Nat.zero_le _,fun r h => by cases h⟩,y.paths,y.upper,
      y.forward du f.cut.sub v.feed.guide v.arrival.paths w,?_⟩
    intro j h _ i r p
    change j ∈ j₀.unused \ (z₀.sources \ P₀) at h
    rw [y.labels] at h
    obtain ⟨d,l⟩ := Active.survived.mp r
    exact fix E du i d l j h p (v.read _ (sdiff_subset_sdiff
      (u.trans f.cut.sub) Subset.rfl h) _ (y.lives du f.cut.sub v.arrival.paths w i r).mem p)
  have g : Feed (j₀.next z₀ y₀.value out₀ P₀ ℓ₀) bal R k := ⟨f₀,e₀,m⟩
  refine ⟨_,⟨g,v.fresh_cursors w f b du g,V₀.2⟩,V₀,z,?_⟩
  rw [y.labels]
  intro j h i r p
  have e := u (mem_sdiff.mp h).1
  rw [late _ r (fun m => (lt_irrefl _) (f.order _ (u m) _ r)) _ h p]
  exact v.unlit _ (sdiff_subset_sdiff (u.trans f.cut.sub) Subset.rfl h) _
    (f.future r) (f.order _ e _ r) p

end
end FastLDMI.Blocking.Tree.Tier.Wide
