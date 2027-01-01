import FastLDMI.Blocking.Pipe.Series.Records

/-! A ledger balances its insertion and actual request costs against potential regardless of the period's outcome. -/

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

theorem balance {f : Memo.Frame (Index d) K}
    (w : (frame z₀ (current z₀)).Change out₀ f P₀ k) :
    z₀.volume (current z₀) out₀ + f.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  have l := w.price g.valid (s.prepared g) t.solved
  have v := s.charges g
  have u := (Scan.prefix t.process).2.1
  rw [BandInput.asks,List.length_map] at u
  change z₀.roots (current z₀) out₀ + f.reserve ≤
    c₀.frame.reserve + 2*c₀.frame.added (frame z₀ (current z₀)) + out₀.size at l
  unfold BandInput.volume
  omega

theorem secure {c : Context d K}
    (h : ∀ j ∈ c.allowed \ c.frame.S, j ∈ z₀.avail \ z₀.sources ∧
      Backward z₀.raw c.frame.A (current z₀) c.frame.L j) :
    Safe c y₀.value.pages :=
  .inr ⟨V,W,z₀.screen x a.shape,z₀.avail,z₀.sources,current z₀,rfl,rfl,t.exactPages,
    (s.eligible g).good a,h⟩

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
