import NR15.Tier.VgBudget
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
namespace Erased
variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) {N R : I → ℕ}
  {θ : I → ℝ} {δ : ℝ}
  (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
theorem accept_eq (z : Vault F) (u : Mem Bool) : Vault.accepted (trimVault z) u = Vault.accepted z u := rfl
include p v





theorem pay_dyes : Paid F (blends a α β)
    (fun i => Vault.dyes (trimVault ((a i).a.vault α β))) (bill N R θ δ) := by
  have f : Fixed F (fun z : (Vault F × ℕ) × ℕ => decide (Vault.point z.1.1 z.1.2 z.2 ≠ 0)) :=
    fixed_point.seq (show Fixed F (fun y : F => decide (y ≠ 0)) by circuit)
  apply Paid.input.fst.fst.seq
  apply Fixed.flags Fixed.left.fst Fixed.left.snd f _ (budget a p v)
  intro i
  change ((a i).n:ℝ)*((Digit.height (a i).a.d.x:ℝ)+1) ≤ _
  rw [mul_comm,← Nat.cast_add_one]
  exact ((v i).area p (v i).row (v i).width).2.2

theorem pay_colors :
    Paid F (blends a α β) (fun i => Blend.shades (blends a α β i)) (bill N R θ δ) := by
  let l := fun i => (blends a α β i,Vault.dyes (trimVault ((a i).a.vault α β)))
  have y := Fixed.payTab (show Fixed F (fun e : Blend F × Mem Bool => Blend.n e.1) by circuit)
    (.bit false) (show Fixed F (fun z : (Blend F × Mem Bool) × ℕ =>
      if Blend.on z.1.1 z.2 then z.1.2 z.2 else decide (z.2 < Blend.cut z.1.1)) by circuit)
    l (budget a p v) (fun i => (v i).enough p (v i).width)
  refine ((Paid.input.pair (pay_dyes a α β p v)).seq y).congr ?_
  intro i
  funext j
  by_cases h : j < Blend.n (blends a α β i)
  · rw [Blend.shades,tab_in _ _ h]
    dsimp only [l]
    rw [tab_in _ _ h,Blend.shade,Vault.dyes,
      tab_in _ _ (show j < Vault.n (trimVault ((a i).a.vault α β)) from h)]
    rfl
  dsimp only [l]
  rw [Blend.shades,tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

theorem pay_units : Paid F (base a) (fun i => (a i).a.d.units) (bill N R θ δ) :=
  pay_plant (.bit false) (show Fixed F (fun x : Request F => x.1.rows) by circuit)
    (show Fixed F (fun z : Request F × ℕ => z.1.2.1.1.2 z.2) by circuit)
    (show Fixed F (fun z : Request F × ℕ => z.1.2.1.2.2.1.1.2 z.2) by circuit)
    (.bit true) _ (budget a p v) (fun i => (v i).enough p (v i).count)

theorem pay_allowed : Paid F (amounts a α β)
    (fun i => Vault.accepted (trimVault ((a i).a.vault α β)) (a i).a.d.units) (bill N R θ δ) := by
  apply (Paid.input.snd.fst.fst.pair (Paid.input.fst.seq (pay_units a p v))).seq
  exact Fixed.payTab (show Fixed F (fun z : Vault F × Mem Bool => Vault.n z.1) by circuit)
    (.bit false) (show Fixed F (fun z : (Vault F × Mem Bool) × ℕ =>
      z.1.2 z.2 || decide (Vault.off z.1.1 z.2 ≠ 0)) by circuit)
    _ (budget a p v) (fun i => (v i).enough p (v i).width)

theorem pay_maps : Paid F (amounts a α β) (maps a α β) (bill N R θ δ) := by
  have u := Paid.input (F:=F) (a:=amounts a α β) (T:=bill N R θ δ)
  have e := (u.snd.seq (pay_colors a α β p v)).congr (fun i => shades_eq ((a i).blend α β))
  have f := (pay_allowed a α β p v).congr (fun i => accept_eq ((a i).a.vault α β) (a i).a.d.units)
  exact u.snd.pair ((u.snd.fst.fst.fst.fst.pair (f.pair e)).seq
    (pay_build _ (budget a p v) (fun i => (v i).enough p (v i).width)))

end Erased
end NR15.Tier.Market

