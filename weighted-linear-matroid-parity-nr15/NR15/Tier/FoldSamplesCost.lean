import NR15.Tier.FoldWindowCost
import NR15.Tier.FoldPlanCost
import NR15.Tier.FoldClockCost
/-! Build the matrix, the masks and the time queries once.
The single batched answer gives the full and truncated entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r : Slot x} {p : Level.Sound n x}

namespace Wave
variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ}
  (p₀ : ∀ i, Level.Sound (t i) (u i))

variable {σ : ℝ} (s : 5/4 < σ) (K : I → Grid F)
include s

theorem pay_readings :
    Paid F (fun i => timed (u i)) (fun i => (getR (u i),getC (u i)))
      (fun i => fee σ (u i)) := by
  have r : Fixed F (fun v : (Book F × Mem ℕ) × ℕ =>
    let b := Level.count v.1.1.1
    if v.2 < b then (v.2,v.1.1.2.1) else (headAt v.1.1.2 (v.2-b),v.1.2 (v.2-b))) := by circuit
  have c : Fixed F (fun v : (Book F × Mem ℕ) × ℕ =>
    let b := Level.width v.1.1.1
    if v.2 < b then (v.2,v.1.1.2.1) else (headAt v.1.1.2 (v.2-b),v.1.2 (v.2-b))) := by circuit
  have a : Fixed F (fun v : Book F × Mem ℕ => rows v.1) := by circuit
  have d : Fixed F (fun v : Book F × Mem ℕ => cols v.1) := by circuit
  exact (Fixed.payTab a ((Fixed.num 0).pair (.num 0)) r (fun i => timed (u i))
    (budget σ u) (fun i => (paidBox s (u i)).1)).pair
    (Fixed.payTab d ((Fixed.num 0).pair (.num 0)) c (fun i => timed (u i))
      (budget σ u) (fun i => (paidBox s (u i)).2.1))

include p₀

def work (x : Cabinet F) (K : Grid F) :=
  job (book x) K (priority (Level.directory x)) (queue x)

theorem pay_work :
    Paid F (fun i => (book (u i),K i)) (fun i => work (u i) (K i))
      (fun i => fee σ (u i)) := by
  have a : Fixed F (fun v : Book F × Grid F => (rows v.1,cols v.1)) := by circuit
  have b := budget σ u
  have r := (pay_time p₀).mono (fun i => small_fee σ (u i))
  have j := (Paid.input.pair ((pay_time p₀).seq (pay_queue p₀))).seq (pay_schedule p₀)
  have v := (j.mono (fun i => small_fee σ (u i))).pair (r.seq (pay_readings s))
  exact (a.paid _ b).pair ((pay_source s K).pair ((Fixed.var.fst.paid _ b).seq v))

theorem pay_result :
    Paid F (fun i => (book (u i),K i)) (fun i => resultGrid (u i) (K i))
      (fun i => fee σ (u i)) :=
  (pay_work p₀ s K).seq ((PartialMove.paid (fun i => work (u i) (K i)) (dense s u)).mono
    (fun i => (min_le_left _ _).trans (big_fee σ (u i))))

end Wave
end NR15.Tier.Fold
