import NR15.Tier.LrBasic
import NR15.Tier.LrArithmetic
import NR15.Tier.SgFinal
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


def RoutePermit (n d N H Q : ℕ) (κ : Replace.Packet F) (m : Mem Bool) :=
  ∃ (_inst : NeZero n) (μ : Fin n → Prop), Engine n d N H Q κ μ m

def Permit (n d N H Q : ℕ) (κ : Replace.Packet F) (m : Mem Bool) :=
  ∃ (_inst : NeZero n) (μ : Fin n → Prop), Given n d N H Q κ μ m

theorem Permit.route (p : Permit n d N H Q κ m) : RoutePermit n d N H Q κ m := by
  obtain ⟨z,μ,h⟩ := p
  exact ⟨z,μ,h.engine⟩

structure Funding (δ : ℝ) (n N H Q : ℕ) : Prop where
  bound : n ≤ N
  budget : 1 ≤ price δ N H Q
  strip : 1 ≤ adjust δ H (sheet N H Q)
  constant : base N ≤ price δ N H Q
  ceiling : (H*H:ℝ)*base N ≤ price δ N H Q

theorem widths (p : RoutePermit n d N H Q κ m) : Widths n d N H κ := by
  obtain ⟨_,_,h⟩ := p
  exact h.toWidths

theorem RoutePermit.funding (p : RoutePermit n d N H Q κ m) (s : 0 ≤ δ) :
    Funding δ n N H Q := by
  obtain ⟨i,_,h⟩ := p
  letI : NeZero n := i
  have v₀ := base_total_le s h.wide h.positive Q
  exact ⟨h.cols,(one_base _).trans v₀,sheet_count h.wide h.positive s Q,
    v₀,base_total s h.wide h.positive Q⟩

theorem RoutePermit.area (p : RoutePermit n d N H Q κ m) (s : 0 ≤ δ) :
    Transmit.Area d n (price δ N H Q) := by
  have a := p.funding s
  have b := widths p
  refine ⟨(base_nat (b.rows.trans b.cols)).trans a.constant,
    (base_nat b.cols).trans a.constant,?_⟩
  have u : (d:ℝ) ≤ (H*H:ℝ) := by exact_mod_cast b.rank
  exact (mul_le_mul u (base_nat b.cols) (by positivity) (by positivity)).trans a.ceiling

theorem RoutePermit.count (p : RoutePermit n d N H Q κ m) (s : 0 ≤ δ) :
    (κ.1:ℝ) * base N ≤ price δ N H Q := by
  have u : (κ.1:ℝ) ≤ (H*H:ℝ) := by exact_mod_cast (widths p).tall
  exact (mul_le_mul_of_nonneg_right u (zero_le_one.trans (one_base N))).trans (p.funding s).ceiling

theorem prepared (d : 0 ≤ δ)
    (h : ∀ i, RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (g i)) :
    Paid F (fun i => ((n₀ i,f i),g i))
      (fun i => (plan (n₀ i) (f i) (g i),times (f i) (plan (n₀ i) (f i) (g i))))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let a := fun i => ((n₀ i,f i),g i)
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  have q : Budget T := fun i => ((h i).funding d).budget
  have p : Budget (fun i => base (N₀ i)) := fun _ => one_base _
  have z := fun i => (h i).count d
  have v := fun i => base_nat (widths (h i)).count
  have b := pay_plan a q p z v (fun i => base_nat (widths (h i)).cols)
    (fun i => base_log (widths (h i)).cols)
  exact b.pair ((Paid.input.fst.snd.pair b).seq (pay_times _ q p z v))

end NR15.Spur

