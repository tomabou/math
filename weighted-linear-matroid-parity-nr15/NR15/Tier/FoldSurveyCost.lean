import NR15.Tier.FoldSamplesCost
/-! Merge the off-line readings and correct every departure.
The only arrays read are numeric outputs of prior programs. -/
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

abbrev Canvas (F : Type) := Book F × Extras × Mem ℕ × Grid F

set_option maxHeartbeats 600000 in
theorem fixed_correct : Fixed F (fun a : (Canvas F × ℕ) × ℕ =>
    correct a.1.1.1 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2 a.1.2 a.2) := by
  circuit

def canvas (x : Cabinet F) (K : Grid F) : Canvas F :=
  (book x,extras (book x),departures (book x),resultGrid x K)

include p₀ s in
theorem pay_canvas :
    Paid F (fun i => (book (u i),K i)) (fun i => canvas (u i) (K i))
      (fun i => fee σ (u i)) := by
  have b := budget σ u
  have z := (pay_extras p₀).pair (pay_departures p₀)
  have v := (Fixed.var.fst.paid (fun i => (book (u i),K i)) b).seq
    (z.mono (fun i => small_fee σ (u i)))
  exact (Fixed.var.fst.paid _ b).pair (v.fst.pair (v.snd.pair (pay_result p₀ s K)))

include p₀ s in
theorem pay_survey :
    Paid F (fun i => (Uncut.thin (u i),K i)) (fun i => survey (u i) (K i))
      (fun i => fee σ (u i)) := by
  have b := budget σ u
  have z := ((Fixed.var.fst.paid (fun i => (Uncut.thin (u i),K i)) b).seq
    ((pay_book p₀).mono (fun i => small_fee σ (u i)))).pair (Fixed.var.snd.paid _ b)
  apply (z.seq (pay_canvas p₀ s K)).seq
  exact Fixed.payRect (Level.fixed_count Fixed.var.fst.fst) (Level.fixed_width Fixed.var.fst.fst)
    fixed_correct (fun i => canvas (u i) (K i)) b (fun i => narrow s (u i))

end Wave
end NR15.Tier.Fold
