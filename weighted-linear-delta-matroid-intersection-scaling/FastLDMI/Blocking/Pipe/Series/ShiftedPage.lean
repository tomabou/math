import FastLDMI.Blocking.Pipe.Series.Paid

/-! The reclassification consults the previous exact pages by the backward Schur lemma on surviving labels. -/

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

variable {r₀ : Claim d D} {E₀ : Table d.capacity K}
variable {j₀ : Shift d V W K} {ℓ₀ : Local d K}
namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w

variable (f : Fence c₀ z₀ H₀ F₀) (b₀ : j₀.MayFollow z₀ r₀ P₀ H₀)
  (du : Route.Dual z₀.raw z₀.sources P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) E₀)
include f b₀ du

theorem fresh_cursors
    (k : (j₀.next z₀ y₀.value out₀ P₀ ℓ₀).Eligible a.rates.shape
      (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused)) :
    let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
    (z.screen x a.rates.shape).ReadyFor z.avail z.sources
      (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused) z.ids.toFinset z.pages := by
  let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
  let R := Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused
  have y := b₀.2 E₀ du
  let u : Screen.Change (z₀.screen x a.rates.shape) z₀.avail z₀.sources (current z₀)
      (z.screen x a.rates.shape) z.avail z.sources R z.ids.toFinset :=
    ⟨rfl,rfl,fun j m _ => y.backward du f.cut.sub (s.eligible g).guide s.paths w j m⟩
  have p := screen_price (a:=z.lens) a.rates a.base k.global (k.shallow a.rates)
  exact u.restore t.exactPages ((s.eligible g).good a.rates) (k.good a.rates) p

theorem fresh_cold (v : Shift.Slow z₀ r₀ P₀ F₀) :
    Cold (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value a.rates.shape
      (j₀.unused \ (z₀.sources \ P₀)) F₀ := by
  have y := b₀.2 E₀ du
  rw [y.labels]
  exact fun j m => s.cold g a t w f v j
    (sdiff_subset_sdiff (y.old.trans sdiff_subset) Subset.rfl m)

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
