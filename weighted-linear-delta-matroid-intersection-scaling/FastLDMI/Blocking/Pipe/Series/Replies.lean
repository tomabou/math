import FastLDMI.Blocking.Pipe.Series.Truncate

/-! A successful ticket is preceded only by rejected tickets. The order statement is at the level of tickets, before any physical reads. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

abbrev Claim (d : Curve.Sizes) (D : Type) := Ticket D d.capacity

def Rejected (z : BandInput d V W D K) (cs : List (Claim d D)) :=
  ∀ t ∈ cs, Closed z.raw z.sources (current z) (z.raw t.left) (z.raw t.right)

def Grant (z : BandInput d V W D K) (out : z.Log (current z)) (r : Claim d D) (P : SetOf d) :=
  ∃ h n, Award z.raw z.sources (current z) out h P n ∧ h.request = Ticket.bid z.raw r

def WonAt (z : BandInput d V W D K) (r : Claim d D) (P : SetOf d) :=
  Best z.raw z.sources (current z) P (z.raw r.left) (z.raw r.right)

theorem trace_start {L : List (Claim d D)} {cs : List (Request D d.capacity K)}
    {r : Request D d.capacity K} {s : List (Request D d.capacity K)}
    (u : L.map (Ticket.bid z₀.raw) = cs ++ r::s) :
    ∃ R t T, L = R ++ t::T ∧ R.map (Ticket.bid z₀.raw) = cs ∧
      r = Ticket.bid z₀.raw t := by
  induction cs generalizing L with
  | nil =>
    cases L with
    | nil => simp at u
    | cons q qs => exact ⟨[],q,qs,rfl,rfl,(List.cons.inj u).1.symm⟩
  | cons p ps ih =>
    cases L with
    | nil => simp at u
    | cons q qs =>
      obtain ⟨g,e⟩ := List.cons.inj u
      obtain ⟨R,t,T,rfl,w,h⟩ := ih e
      exact ⟨q::R,t,T,rfl,by rw [List.map_cons,g,w],h⟩

theorem rejected_of_map (t : z₀.Certified x bal C (current z₀) y₀ out₀)
    {cs : List (Claim d D)} (e : cs.map (Ticket.bid z₀.raw) = out₀.failed) : Rejected z₀ cs :=
  fun r m => t.solved.rejects (Ticket.bid z₀.raw r) (by rw [← e];exact List.mem_map_of_mem m)

end Archive

end
end FastLDMI.Blocking.Tree
