import NR15.Root.Transition

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def N (I : Type) [Fintype I] := Fintype.card I + 1
def R (χ : I → Bool) := (dark χ univ).card + 1

structure Scale (χ : I → Bool) (U : Bool → Finset ℕ) (k : Bool → ℕ) (x : Surface F) : Prop where
  pair : weights x = (N I,R χ)
  top : Chain.cap x = N I
  ub : (U true).card < R χ
  uw : (U false).card < N I
  kb : k true < N I
  kw : k false < R χ

variable (g : Scale χ U k x)

theorem area_eq (g : Scale χ U k x) : area x = N I * R χ := by rw [area,g.pair]
theorem area_pos (g : Scale χ U k x) : 0 < area x := by
  rw [area_eq g]
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem cut_sum (χ : I → Bool) (v : I → ℕ) (a b : ℕ)
    (l : ∀ i, χ i = true → v i ≤ a)
    (r : ∀ i, χ i = false → v i ≤ b) : ∑ i, v i ≤ R χ * a + N I * b := by
  rw [← sum_add_sum_compl (dark χ univ) v]
  apply Nat.add_le_add
  · exact (sum_le_card_nsmul _ _ _ fun i m => l i (mem_filter.mp m).2).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply le_trans (sum_le_card_nsmul _ _ b ?_)
  · exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Nat.le_succ _))
  intro i m
  exact r i (Bool.eq_false_iff.mpr fun d => mem_compl.mp m (mem_filter.mpr ⟨mem_univ _,d⟩))

include g

theorem volume_bound : mass (weight x χ) univ ≤ 2*area x := by
  rw [area_eq g]
  refine (cut_sum χ _ (N I) (R χ) ?_ ?_).trans (by ring_nf; exact le_rfl)
  · intro i t
    simp [weight,g.pair,t,Many.side]
  intro i t
  simp [weight,g.pair,t,Many.side]

theorem expense_bound (p : Function.Injective e)
    (v : ∀ i, Chain.col x (e i) = χ i) :
    expense x U (univ.image e) ≤ 2*(ticks (Chain.cap x)+2)*area x := by
  rw [expense,sum_image p.injOn,area_eq g]
  refine (cut_sum χ _ ((ticks (Chain.cap x)+2)*N I)
      ((ticks (Chain.cap x)+2)*R χ) ?_ ?_).trans (by ring_nf; exact le_rfl)
  · intro i m
    rw [fee,v,m,charge]
    simp only [Bool.not_true]
    nlinarith [g.uw,show (U false).card+1 ≤ N I from g.uw]
  intro i m
  rw [fee,v,m,charge]
  simp only [Bool.not_false]
  nlinarith [g.ub,show (U true).card+1 ≤ R χ from g.ub]

def emptyIndex (_ : Bool) : Index := fun _ => id
def emptyBank : Many.Sides Bank := (fun _ => Forest.zero,fun _ => Forest.zero)

theorem funds_bound : funds U k emptyIndex ≤ 16*area x := by
  rw [area_eq g,funds]; unfold emptyIndex; rw [init_cells,init_cells]
  have a := Nat.mul_le_mul (show 2*(k true+1)-1 ≤ 2*N I by have := g.kb; omega) (le_of_lt g.ub)
  have b := Nat.mul_le_mul (show 2*(k false+1)-1 ≤ 2*R χ by have := g.kw; omega) (le_of_lt g.uw)
  nlinarith

theorem toll_bound : toll I x * rate K h χ univ ≤ (each (Chain.cap x)+3)*2*area x := by
  have a : rate K h χ univ ≤ 2*R χ := by
    apply upper_rate.trans
    unfold R; omega
  have b : toll I x ≤ (each (Chain.cap x)+3)*N I := by
    unfold toll N; nlinarith
  exact (Nat.mul_le_mul b a).trans_eq (by rw [area_eq g]; ring)

end NR15.Root.DNS.Spine

