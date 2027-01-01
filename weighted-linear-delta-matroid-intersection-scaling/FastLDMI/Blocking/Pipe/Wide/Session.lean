import FastLDMI.Blocking.Pipe.Wide.Certified
import FastLDMI.Blocking.Pipe.Series.Truncate
import FastLDMI.Blocking.Pipe.Series.Passing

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

structure Session (m : Archive.State d K) (f : Archive.Context d K) (u : BandInput d V W D K)
    (x : Tools) (bal : Curve.Balanced d) (k c t : ℕ)
    (y : Result (Reply d D K)) (out : u.Log (current u)) : Prop where
  arrival : Arrival m f u
  ready : Archive.Ready m bal f
  covers : Covers x d k c t
  feed : Feed u bal (current u) k
  certified : Wide.Certified x bal c t u (current u) y out

theorem start (w : Swift.Available ω) (v : Arrival m₀ c₀ z₀)
    (g : Archive.Ready m₀ bal c₀) (a : Covers x d k c t)
    (l : d.capacity*k*d.bulk ≤ c*d.trail)
    (e : z₀.table.pending.length ≤ k) (b : Wall.height m₀.cache 0) :
    ∃ y, Period ω x bal z₀ y ∧ ∃ out, Session m₀ c₀ z₀ x bal k c t y out := by
  obtain ⟨y,o,r,s⟩ := period w v g a l e b
  exact ⟨y,o,r,v,g,a,(admitted v g a e b).toFeed,s⟩

variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

theorem Session.rejected {cs : List (Claim d D)}
    (e : cs.map (Ticket.bid z₀.raw) = out₀.failed) : Rejected z₀ cs :=
  fun r m => v.certified.solved.rejects (Ticket.bid z₀.raw r)
    (by rw [← e];exact List.mem_map_of_mem m)

theorem Session.won (w : Grant z₀ out₀ r₀ P₀) : WonAt z₀ r₀ P₀ := by
  obtain ⟨h,n,m,q⟩ := w
  have p := (m.result v.feed.guide v.certified.solved).2.best
  rw [q] at p
  exact p

theorem Session.outcome :
    (y₀.value.choice = none ∧ out₀.winner = none ∧ Rejected z₀ z₀.claims) ∨
    ∃ r P, y₀.value.choice = some (Ticket.bid z₀.raw r,P) ∧ Grant z₀ out₀ r P ∧
      WonAt z₀ r P ∧ ∃ ts rs, z₀.claims = ts ++ r::rs ∧ Rejected z₀ ts := by
  obtain ⟨b,_,u⟩ := v.certified.ordered
  rcases v.certified.choice with ⟨h,f⟩|⟨h,P,n,w,f⟩
  · refine .inl ⟨f,h,v.rejected ?_⟩
    simpa only [BandInput.asks,Ending.ordered,h,u h,Option.toList_none,List.map_nil,
      List.append_nil] using b.symm
  have y : z₀.claims.map (Ticket.bid z₀.raw) =
      out₀.failed ++ h.request::out₀.unused := by
    simpa only [BandInput.asks,Ending.ordered,w.1,Option.toList_some,List.map_cons,
      List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using b.symm
  obtain ⟨ts,r,rs,g,l,e⟩ := trace_start (z₀:=z₀) y
  have d : Grant z₀ out₀ r P := ⟨h,n,w,e⟩
  rw [e] at f
  exact .inr ⟨r,P,f,d,v.won d,ts,rs,g,v.rejected l⟩


end
end FastLDMI.Blocking.Tree.Tier.Wide
