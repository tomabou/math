import FastLDMI.Blocking.Pipe.Series.Replies

/-! Exact control flow after the charged search. The witness contains the extremal feasible support for precisely the first successful request. -/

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

variable {r₀ : Claim d D}

theorem won (w : Grant z₀ out₀ r₀ P₀) : WonAt z₀ r₀ P₀ := by
  obtain ⟨h,n,m,v⟩ := w
  have p := (m.result (s.eligible g).guide t.solved).2.best
  rw [v] at p
  exact p

theorem outcome :
    (y₀.value.choice = none ∧ out₀.winner = none ∧ Rejected z₀ z₀.claims) ∨
    ∃ r P, y₀.value.choice = some (Ticket.bid z₀.raw r,P) ∧ Grant z₀ out₀ r P ∧
      WonAt z₀ r P ∧ ∃ ts rs, z₀.claims = ts ++ r::rs ∧ Rejected z₀ ts := by
  obtain ⟨b,_,u⟩ := Scan.prefix t.process
  rcases t.choice with ⟨h,f⟩|⟨h,P,n,w,f⟩
  · refine .inl ⟨f,h,rejected_of_map t ?_⟩
    simpa only [BandInput.asks,Ending.ordered,h,u h,Option.toList_none,List.map_nil,
      List.append_nil] using b.symm
  have y : z₀.claims.map (Ticket.bid z₀.raw) =
      out₀.failed ++ h.request::out₀.unused := by
    simpa only [BandInput.asks,Ending.ordered,w.1,Option.toList_some,List.map_cons,
      List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using b.symm
  obtain ⟨ts,r,rs,c,l,e⟩ := trace_start (z₀:=z₀) y
  have d : Grant z₀ out₀ r P := ⟨h,n,w,e⟩
  rw [e] at f
  exact .inr ⟨r,P,f,d,s.won g a t d,ts,rs,c,rejected_of_map t l⟩

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
