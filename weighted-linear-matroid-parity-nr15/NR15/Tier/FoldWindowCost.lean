import NR15.Tier.FoldDisplay
import NR53.FastProduct
/-! Dimensions and cost of the off-line matrix pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

namespace Wave
variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ}
  (p₀ : ∀ i, Level.Sound (t i) (u i))

variable {σ : ℝ}

def fee (σ : ℝ) (x : Cabinet F) :=
  Level.rate x + wideTime (σ+1) (rows (book x)) (cols (book x))

theorem small_fee (σ : ℝ) (x : Cabinet F) : Level.rate x ≤ fee σ x :=
  le_add_of_nonneg_right (by unfold wideTime;positivity)

theorem big_fee (σ : ℝ) (x : Cabinet F) :
    wideTime (σ+1) (rows (book x)) (cols (book x)) ≤ fee σ x :=
  le_add_of_nonneg_left (zero_le_one.trans (Level.rate_ge x))

theorem budget (σ : ℝ) (u : I → Cabinet F) : Budget (fun i => fee σ (u i)) :=
  fun _ => (Level.rate_ge _).trans (small_fee _ _)

theorem paidBox (s : 5/4 < σ) (x : Cabinet F) :
    (rows (book x):ℝ) ≤ fee σ x ∧ (cols (book x):ℝ) ≤ fee σ x ∧
    (rows (book x):ℝ) * cols (book x) ≤ fee σ x := by
  have r : 0 < rows (book x) := Nat.succ_pos _
  have h := (wide_cover r (by linarith : 2 ≤ σ+1) (t:=cols (book x))).trans (big_fee σ x)
  have a : 1 ≤ (rows (book x):ℝ) := by exact_mod_cast r
  have b : 1 ≤ (cols (book x):ℝ) := by exact_mod_cast positive (book x)
  exact ⟨(le_mul_of_one_le_right (by positivity) b).trans h,
    (le_mul_of_one_le_left (by positivity) a).trans h,h⟩

theorem narrow (s : 5/4 < σ) (x : Cabinet F) :
    (Level.count x:ℝ) ≤ fee σ x ∧ (Level.width x:ℝ) ≤ fee σ x ∧
    (Level.count x:ℝ) * Level.width x ≤ fee σ x := by
  obtain ⟨a,b,c⟩ := paidBox s x
  have d : (Level.count x:ℝ) ≤ rows (book x) :=
    Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have e : (Level.width x:ℝ) ≤ cols (book x) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  exact ⟨d.trans a,e.trans b,(mul_le_mul d e (by positivity) (by positivity)).trans c⟩

theorem dense (s : 5/4 < σ) (u : I → Cabinet F) :
    Dense F (σ+1) (fun i => rows (book (u i))) (fun i => cols (book (u i))) := by
  refine ⟨?_,by linarith,fun _ => Nat.succ_pos _,fun _ => Nat.le_add_left _ _⟩
  rw [show σ+1=9/4+(σ-5/4) by ring]
  exact square_product F _ (by linarith)

theorem pay_source (s : 5/4 < σ) (K : I → Grid F) :
    Paid F (fun i => (book (u i),K i)) (fun i => source (book (u i)) (K i))
      (fun i => fee σ (u i)) := by
  have e : Fixed F (fun v : ((Book F × Grid F) × ℕ) × ℕ =>
    fetch (Level.count v.1.1.1.1) v.1.1.2 v.1.2 v.2) := by circuit
  exact Fixed.payRect (n:=fun v : Book F × Grid F => rows v.1) (by circuit)
    (m:=fun v => cols v.1) (by circuit) e (fun i => (book (u i),K i))
    (budget σ u) (fun i => paidBox s (u i))

end Wave
end NR15.Tier.Fold
