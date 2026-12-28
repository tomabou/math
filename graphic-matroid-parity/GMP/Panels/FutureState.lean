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


def Reachable (B : Face.Stair.Table I E Bit r) (g : Fin m → I) (x : I → Selection m → E)
    (Q : Selection m) (h : I → ℕ) (D : Finset (Fin r)) :=
  (boundary B x g h D Q).det ≠ 0

theorem reach (contract : Contracts B g x hZ k) (i : ℕ)
    (sub : D ⊆ Z) (amount : D.card = 2*i) (mass : Q.card = i*(2*k+1))
    (eq : size g Q = h) (reg : PivotOK hZ (s ∆ Q) (Z \ D)) :
    Reachable B g x Q h D := by
  have release : (Z \ (Z \ D)).card = 2*i := by
    rw [Finset.sdiff_sdiff_eq_self sub,amount]
  have claim := contract i _ (sdiff_subset (t := D)) release Q mass h eq
  rw [Finset.sdiff_sdiff_eq_self sub] at claim
  exact claim.mp reg

theorem Reachable.used (f : Reachable B g x Q h D) (i : I) (pos : 0 < h i) :
    ∃ v, B v (.inr (.inl (i,h i-1,x i (part g Q i)))) ≠ 0 := by
  by_contra! bad
  apply f
  apply Matrix.det_eq_zero_of_column_eq_zero (top D i pos)
  exact fun j => bad _

theorem universal {X : Type} [f : Fintype X] [d : DecidableEq X]
    {M : Matrix X X Bit} (nz : M.det ≠ 0) :
    ∀ (u : Fintype X) (v : DecidableEq X), @Matrix.det X v u Bit _ M ≠ 0 := by
  intro u v
  have : u = f := Subsingleton.elim _ _
  have : v = d := Subsingleton.elim _ _
  subst u v
  exact nz

theorem Reachable.det (f : Reachable B g x Q h D) (last : Terminal g x Q w) :
    ∀ [Fintype (Frame h D)] [DecidableEq (Frame h D)], (selected B D w).det ≠ 0 :=
  by
  have t := universal ((last.compress (B := B) (D := D)).trans_ne f)
  exact fun u v => t u v

end GMP.Panels.Shell
