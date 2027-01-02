import NR15.Tier.MixReady
/-! Aggregate the two passes. Long external tests are used only on
dark slots. All other tests have a short external dimension. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)

variable {R D : ℕ} {dark : Bool} {G : Grid F}


theorem by_key :
    ∑ j ∈ range b.n, Passage.units (b.pass α β R D dark G) j =
      ∑ i : b.J, Passage.units (b.pass α β R D dark G) (key i) := by
  have s : (univ : Finset b.J).image key ⊆ range b.n := by
    intro j e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (pivot i).isLt
  rw [← sum_subset s ?_,sum_image key_inj.injOn]
  intro j u t
  have e : Passage.doIt (b.pass α β R D dark G) j ≠ true := by
    intro c
    obtain ⟨i,rfl,_⟩ := b.active α β (mem_range.mp u) c
    exact t (mem_image_of_mem key (mem_univ _))
  rw [Passage.units,Passage.load,ite_eq_right e,mul_zero]

theorem dark_load (i : b.J) :
    Passage.load (b.pass α β R D true G) (key i) ≤ 35*b.mass i := by
  rw [Passage.load]
  split
  next e =>
    have v := Bool.and_eq_true_iff.mp e
    have t := of_decide_eq_true v.1
    have h : b.a.Small i :=
      (b.mass_at α β (R:=R) (D:=D) (dark:=true) (G:=G) i).symm.trans_le (of_decide_eq_true v.2)
    have c := b.count α β (R:=R) (D:=D) (G:=G) i h
    rw [rack,b.mass_at]
    omega
  exact Nat.zero_le _

theorem all_load {j : ℕ} (_l : j < b.n) :
    Passage.load (b.pass α β R D dark G) j ≤ 53*b.a.d.load j := by
  rw [Passage.load]
  split
  next e =>
    have t := of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
    have v := b.list_bound α β (R:=R) (D:=D) (G:=G) (dark:=dark) j
    have c : rows (Passage.x (b.pass α β R D dark G) j) ≤ 2*b.a.d.load j := by
      rw [← b.loaded α β (R:=R) (D:=D) (G:=G) (dark:=dark) j]
      unfold rows pairs Gather.size
      omega
    rw [rack]
    omega
  exact Nat.zero_le _

variable {N : ℕ} {θ : ℝ} (w : b.Bounds N R θ)
include w

theorem dark_valid (g : D ≤ N) :
    Passage.Valid (b.pass α β R D true G) N θ := by
  apply b.pass_valid α β w
  rw [b.by_key,show Passage.units (b.pass α β R D true G) =
    fun j => (D+R) * Passage.load (b.pass α β R D true G) j from rfl]
  rw [← mul_sum]
  have t : (∑ i : b.J, Passage.load (b.pass α β R D true G) (key i)) ≤ 35*R := by
    refine (sum_le_sum (fun i _ => b.dark_load α β i)).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (b.total.trans (by have := w.rows;omega))
  exact (Nat.mul_le_mul (show D+R ≤ 2*N by have := w.high;omega) t).trans
    (by nlinarith)

theorem all_valid (g : D ≤ R) :
    Passage.Valid (b.pass α β R D dark G) N θ := by
  apply b.pass_valid α β w
  rw [show Passage.units (b.pass α β R D dark G) =
    fun j => (D+R) * Passage.load (b.pass α β R D dark G) j from rfl,← mul_sum]
  have t : (∑ j ∈ range b.n, Passage.load (b.pass α β R D dark G) j) ≤ 53*N := by
    refine (sum_le_sum (fun j e => b.all_load α β (mem_range.mp e))).trans ?_
    rw [← mul_sum,b.a.d.sum_payload]
    exact Nat.mul_le_mul_left _ w.pairs
  exact (Nat.mul_le_mul (show D+R ≤ 2*R by omega) t).trans (by nlinarith)

end Hybrid
end NR15.Tier.Market
