import NR15.Exception.ProductPay
import NR15.Exception.RecordPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


variable {Z : Type} {a₀ : ι → Z} {B₀ : ι → Grid F}

theorem pay_selected (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (w : ∀ i, Runs (D₀ i) (s₀ i)) (b : Budget S)
    (q : ∀ i, (pool (N₀ i) (b₀ i) (k₀ i):ℝ) ≤ S i)
    (ps : Paid F a₀ s₀ S) (pd : Paid F a₀ D₀ S) (py : Paid F a₀ B₀ S) :
    Paid F a₀ (fun i => selectRows (s₀ i) (D₀ i) (B₀ i)) S := by
  have f : Fixed F (fun u : ((ℕ × Directory × Grid F) × ℕ) × ℕ =>
    u.1.1.2.2 (row u.1.1.2.1 u.1.2) u.2) := by unfold row; circuit
  refine (ps.pair (pd.pair py)).seq
    (Fixed.right.fst.fst.fst.fst.payRect Fixed.left f _ b fun i => rect_cost ?_)
  exact (Nat.cast_le.mpr ((work_mono (w i).bound le_rfl).trans (z i).table)).trans (q i)

theorem pay_gather (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (b : Budget S) (q : ∀ i, (pool (N₀ i) (b₀ i) (k₀ i):ℝ) ≤ S i)
    (ps : Paid F a₀ s₀ S) (pl : Paid F a₀ l₀ S)
    (pp : Paid F a₀ p₀ S) (px : Paid F a₀ X₀ S) :
    Paid F a₀ (fun i => gathered (l₀ i) (s₀ i) (p₀ i) (X₀ i)) S := by
  have f : Fixed F (fun u : (((ℕ × ℕ) × Mem ℕ × Grid F) × ℕ) × ℕ =>
    u.1.1.2.2 (u.1.1.2.1 u.1.2) u.2) := by circuit
  exact ((ps.pair pl).pair (pp.pair px)).seq (Fixed.left.fst.payRect Fixed.left.snd f _ b
    fun i => rect_cost ((Nat.cast_le.mpr (z i).gather).trans (q i)))

local notation "T" => fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)

theorem pay_exact (d₁ : 0 < δ)
    (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (w : ∀ i, Thin (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i) (D₀ i))
    (pb : Paid F a₀ b₀ T) (pr : Paid F a₀ r₀ T) (pl : Paid F a₀ l₀ T) (ps : Paid F a₀ s₀ T)
    (pp : Paid F a₀ p₀ T) (pa : Paid F a₀ A₀ T) (px : Paid F a₀ X₀ T) (pd : Paid F a₀ D₀ T) :
    Paid F a₀ (fun i => exactRows (r₀ i) (l₀ i) (s₀ i) (p₀ i) (A₀ i) (X₀ i) (D₀ i)) T := by
  have b : Budget T := fun i => (z i).big d₁.le
  have q := fun i => (z i).raw d₁.le
  have y := ((pr.pair ps).pair (pp.pair pa)).seq (paid_history z p₀ A₀ b q)
  exact product_one d₁ z w pb pd ps pl
    (pay_selected z (fun i => (w i).runs) b q ps pd y.snd) (pay_gather z b q ps pl pp px)


end NR15.Exception.Kernel
