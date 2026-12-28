import GMP.Panels.SheetContract

namespace GMP.Panels.Shell

open UMP UMP.HI UMP.HI.Face.Stair UMP.Shell.Chain
open Matrix Finset Sum UMP.Augment UMP.Dictionary GMP.Certificate
open scoped symmDiff

variable {I E : Type} {m r k : ℕ} [Fintype I] [DecidableEq I]
  {h : I → ℕ} {D : Finset (Fin r)} {w : Display h E}
  {g : Fin m → I} {x : I → Selection m → E} {Q : Selection m}
  {B : Face.Stair.Table I E Bit r} {A : PairMatrix Bit r m} {s : Selection m}
  {Z : Finset (Fin r)} {hZ : Completed A s Z}

theorem carry [AddCommGroup E] [Module Bit E]
    (contract : Contracts B g x hZ k) (i : ℕ)
    (sub : D ⊆ Z) (amount : D.card = 2*i) (mass : Q.card = i*(2*k+1))
    (eq : size g Q = h) (last : Terminal g x Q w)
    (reg : ∀ [Fintype (Frame h D)] [DecidableEq (Frame h D)], (selected B D w).det ≠ 0) :
    Exchange hZ (s ∆ Q) (Z \ D) i (2*k+1) :=
  committed contract i sub amount mass eq last reg

end GMP.Panels.Shell
