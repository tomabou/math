import GMP.Panels.Shell

namespace GMP.Panels.Shell

open UMP UMP.HI UMP.HI.Face.Stair UMP.Shell.Chain
open Matrix Finset Sum UMP.Augment UMP.Dictionary GMP.Certificate
open scoped symmDiff

variable {I E : Type} {m r k : ℕ} [Fintype I] [DecidableEq I]
  {h : I → ℕ} {D : Finset (Fin r)} {w : Display h E}
  {g : Fin m → I} {x : I → Selection m → E} {Q : Selection m}
  {B : Face.Stair.Table I E Bit r} {A : PairMatrix Bit r m} {s : Selection m}
  {Z : Finset (Fin r)} {hZ : Completed A s Z}

theorem nonzero (last : Terminal g x Q w) (reg : (selected B D w).det ≠ 0) :
    (boundary B x g h D Q).det ≠ 0 :=
  (last.compress (B := B) (D := D)).symm.trans_ne reg

theorem committed [AddCommGroup E] [Module Bit E]
    (contract : Contracts B g x hZ k) (i : ℕ)
    (sub : D ⊆ Z) (amount : D.card = 2*i) (mass : Q.card = i*(2*k+1))
    (eq : size g Q = h) (last : Terminal g x Q w)
    (reg : (selected B D w).det ≠ 0) :
    Exchange hZ (s ∆ Q) (Z \ D) i (2*k+1) := by
  have remain : Z \ D ⊆ Z := sdiff_subset
  have release : (Z \ (Z \ D)).card = 2*i := by
    rw [Finset.sdiff_sdiff_eq_self sub,amount]
  have claim := contract i _ remain release Q mass h eq
  rw [Finset.sdiff_sdiff_eq_self sub] at claim
  have hp := claim.mpr (nonzero last reg)
  have count : (s ∆ Q).card = s.card + i := by
    have := hZ.2
    have := ((pivot_iff hZ).mp hp).2.2
    have := card_le_card remain
    rw [card_sdiff_of_subset remain] at release
    omega
  apply Exchange.of_tight hZ ((pivot_iff hZ).mp hp).2 remain
  refine ⟨((pivot_iff hZ).mp hp).2.independent,count,?_⟩
  rw [← volume_delta g,symmDiff_symmDiff_cancel_left,volume,mass]

end GMP.Panels.Shell
