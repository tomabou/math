import NR53.HarrierKeep
import NR53.PloverFlashCost

/-! Tabulate only endpoint names. Filter them with one bounded predicate per endpoint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}

theorem paid_dualEnds (d : I → Alarm.Record) (h : Budget T)
    (l : ∀ i, (((d i).1+(d i).1:ℕ):ℝ) ≤ T i) :
    Paid F d (fun i => dualEnds (d i)) T := by
  have k := (Fixed.left (F:=F) (X:=ℕ) (Y:=Mem Alarm.Addr))
  have q := k.inc k
  exact (q.paid d h).pair (q.payTab (.num 0)
    ((SparseUpdate.fixed_code Fixed.left Fixed.right).dec (.num 1)) d h l)

theorem fixed_keepAt {a k : X → ℕ} {f : X → Mem F} (b : Fixed F a) (u : Fixed F f)
    (l : Fixed F k) : Fixed F (fun x => keepAt (a x) (f x) (k x)) :=
  (l.lt b).by_test (u.get l).isZero.neg (.bit false)

theorem pay_retained (x : I → ℕ × Mem F × Ids) (h : Budget T)
    (l : ∀ i, ((x i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => retained (x i).1 (x i).2.1 (x i).2.2) T := by
  refine Paid.input.snd.fst.pair ?_
  apply Reserve.paid_gather (V:=fun _ => 1) (f:=fun i => keepAt (x i).1 (x i).2.1)
    (Reserve.fixed_blank.paid _ h) Paid.input.snd.snd h (fun _ => le_rfl)
    (fun i => by simpa using l i)
  exact (fixed_keepAt Fixed.left.fst Fixed.left.snd.fst Fixed.right).paid _ (fun _ => le_rfl)

def attempt (z : Spot F × ℕ) : Bool × Shears F :=
  (trialFast z.1 z.2,quickShear z.1)

theorem pay_attempt (x : I → Spot F × ℕ) (h : Budget T)
    (l : ∀ i, (((x i).1.2.2.1+(x i).1.2.2.1:ℕ):ℝ) ≤ T i)
    (a : Paid F x (fun i => checkSpot (x i).1) T) :
    Paid F x (fun i => attempt (x i)) T := by
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  have g := p.fst.snd.snd.seq (paid_dualEnds _ h l)
  have v := (p.fst.fst.fst.fst.fst.pair (a.snd.pair g)).seq (pay_retained _ h l)
  exact ((p.pair a.fst).thenFixed
    ((Fixed.left.fst.fst.snd.lt Fixed.left.snd).both Fixed.right) h).pair v

end NR53.Front.Look.ScanEnv
