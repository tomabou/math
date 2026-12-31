import Rank2.Dense.Height
import Rank2.Dense.Semantics
import Rank2.Assembly.Theorem

/-! The dense and factored interfaces agree on every mask. Correctness,
time and the peak rational length are all about the same program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

open Polynomial
variable {P : ℕ[X]} {full : Bool} {q : Rank2.Solver n p m}

abbrev Algorithm (n p m : ℕ) := Code (Buffers n p m) (Both Index (Mask m))

def Works (full : Bool) (q : Algorithm n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Buffers n p m K), Promise 2 a →
    let R := q.run (fun _ => 0) a
    Correct full a R.val ∧ R.work ≤ w) ∧
  (∀ a : Buffers n p m ℚ, Promise 2 a →
    let R := q.run bits a
    Correct full a R.val ∧ R.work ≤ w ∧ R.peak ≤ P.eval (length a))

def compose (q : Rank2.Solver n p m) : Algorithm n p m :=
  .seq (prepare n p m) q

theorem compose_ok (hq : Assembly.Works full q w (guard P n p)) :
    Works full (compose q) (prepareW n p m + w) (wrap P) := by
  constructor
  · intro K _ _ a ha
    have hl : Low none 0 a := fun _ _ _ => le_rfl
    obtain ⟨x,hw,hx,_⟩ := prepare_ok hl ha
    obtain ⟨hr,hc,hs⟩ := hq.1 K x
    change Meets ((_ : Code _ _).run (fun _ => 0) a) x (prepareW n p m) (ceiling 0) at hw
    simp only [compose,Code.run,Run.bind_val,Run.bind_work,hw.1]
    exact ⟨hx.correct hr hs,Nat.add_le_add hw.2.1 hc⟩
  · intro a ha
    obtain ⟨x,hw,hx,hb⟩ := prepare_ok (low a) ha
    obtain ⟨hr,hc,hp,hs⟩ := hq.2 x
    change Meets ((_ : Code _ _).run bits a) x (prepareW n p m) (ceiling (length a)) at hw
    simp only [compose,Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,hw.1]
    exact ⟨hx.correct hr hs,Nat.add_le_add hw.2.1 hc,
      (max_le_max hw.2.2 hp).trans (peak_bound P hb)⟩

/-- The dense-read lower bound applies to the very same run, including
the case where a support is requested. -/
theorem Works.must_read {r : Algorithm n p m} (hr : Works full r w P)
    (K : Type) [Field K] [DecidableEq K] (h : K → ℕ) :
    (m+1)*n*p ≤ (r.run h (0 : Buffers n p m K)).work := by
  have ht (a : Buffers n p m K) (ha : Promise 2 a) :
      ((r.seq .fst).run h a).val = fracRank (symbol a) := by
    change (r.run h a).val.1 = _
    rw [(r.run_same h (fun _ => 0) a).1]
    exact (hr.1 K a ha).1.rank
  simpa only [Code.run, Run.bind_work, Run.pure,Nat.add_zero] using rank_two_lower _ h ht

end Rank2.Audit.Dense
