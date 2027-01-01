import FastLDMI.Blocking.Pipe.Series.Shift

/-! The logical next period has no invoices and no new columns. The observed palette and active prefix are supplied by the previous search. -/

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

variable {j₀ : Shift d V W K} {r₀ : Claim d D}

namespace Shift

def next (j : Shift d V W K) (z : BandInput d V W D K)
    (y : Reply d D K) (out : z.Log (current z)) (P : SetOf d) (m : Local d K) :
    BandInput d V W D K :=
  ⟨j.table,j.lens,[],[],j.unused,z.sources \ P,current z \ z.sources,out.colors,m,y.pages⟩

theorem prior_eq (j : Shift d V W K) (θ : MM.Kernels)
    (t : z₀.Certified x bal C (current z₀) y₀ out₀) (r : Claim d D) (P : SetOf d) :
    (j.prior θ bal z₀ y₀.value r P).value =
    j.next z₀ y₀.value out₀ P (roll θ bal z₀ y₀.value r P).value := by
  simp only [prior,subtract_eq,t.colors,t.reached,next]

theorem follow (j : Shift d V W K) (z : BandInput d V W D K)
    (y : Reply d D K) (out : z.Log (current z)) (P : SetOf d) (m : Local d K) (R : SetOf d) :
    frame (j.next z y out P m) R = j.freshFrame z out P R := rfl

end Shift

structure Passage (j : Shift d V W K) (z : BandInput d V W D K)
    (y : Reply d D K) (out : z.Log (current z)) (P F : SetOf d) (m : Local d K)
    (h : Curve.Balanced d) (x : Curve.Schedule) (R : SetOf d) : Prop where
  arrived : (j.next z y out P m).Admitted x h R
  valid : (j.freshFrame z out P R).valid
  paid : ∃ n, (frame z (current z)).Change out (j.freshFrame z out P R) P n
  cold : Cold m h (j.unused \ (z.sources \ P)) F

end Archive

end
end FastLDMI.Blocking.Tree
