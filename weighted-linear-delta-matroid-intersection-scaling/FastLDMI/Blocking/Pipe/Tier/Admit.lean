import FastLDMI.Blocking.Pipe.Tier.Invoice

/-! Only entries whose row survives are observed. The algebraic dual does not have to be formed by the program. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c h j i r q z ℓ C G L M : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
open Archive
namespace Combine

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

variable {r₀ : Claim d D} {E₀ : Table d.capacity K}

variable {j₀ : Shift d V W K} {ℓ₀ : Local d K}
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w


theorem admit (f : Fence c₀ z₀ H₀ F₀) (b : j₀.MayFollow z₀ r₀ P₀ H₀)
    (win : Grant z₀ out₀ r₀ P₀) (m : Wall.height ℓ₀ d.localRank)
    (fix : ∀ E, Route.Dual z₀.raw z₀.sources P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) E →
      ∀ i ∈ j₀.unused, Live z₀.raw E z₀.sources H₀ P₀ i → ∀ j ∈ j₀.unused \ z₀.sources,
      (standard a.rates.shape).block i = (standard a.rates.shape).block j →
        Wall.cell (standard a.rates.shape) y₀.value.cache j i = z₀.raw j i →
        Wall.cell (standard a.rates.shape) ℓ₀ j i = j₀.raw j i)
    (late : ∀ i ∉ j₀.unused, ∀ j ∈ j₀.unused \ z₀.sources,
      (standard a.rates.shape).block i = (standard a.rates.shape).block j →
        Wall.cell (standard a.rates.shape) ℓ₀ j i =
          Wall.cell (standard a.rates.shape) y₀.value.cache j i) :
    ∃ R, Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ a.rates.shape x R := by
  obtain ⟨_,E,du,_⟩ := s.rolled g a t w
  let R := Active.survivors z₀.raw E z₀.sources H₀ P₀ j₀.unused
  have y := b.2 _ du
  have u := y.old.trans sdiff_subset
  have z := s.fresh_paid g a t w f b du win
  have v := (z.choose_spec.solved (s.valid g a.rates t) t.solved).1
  have k : (j₀.next z₀ y₀.value out₀ P₀ ℓ₀).Eligible a.rates.shape R := by
    refine ⟨⟨b.1,m,Nat.zero_le _,Nat.zero_le _,fun r h => by cases h⟩,y.paths,y.upper,
      y.forward du f.cut.sub (s.eligible g).guide s.paths w,?_⟩
    intro j h _ i r p
    change j ∈ j₀.unused \ (z₀.sources \ P₀) at h
    rw [y.labels] at h
    obtain ⟨d,l⟩ := Active.survived.mp r
    exact fix E du i d l j h p (s.read g a.rates t _ (sdiff_subset_sdiff
      (u.trans f.cut.sub) Subset.rfl h) _ (y.lives du f.cut.sub s.paths w i r).mem p)
  refine ⟨_,⟨k,s.fresh_cursors g a t w f b du k,v.2⟩,v,z,?_⟩
  rw [y.labels]
  intro j h i r p
  have e := u (mem_sdiff.mp h).1
  rw [late _ (fun m => (lt_irrefl _) (f.order _ (u m) _ r)) _ h p]
  exact s.unlit g a.rates t _ (sdiff_subset_sdiff (u.trans f.cut.sub) Subset.rfl h) _
    (f.future r) (f.order _ e _ r) p


end Combine

end
end FastLDMI.Blocking.Tree.Tier
