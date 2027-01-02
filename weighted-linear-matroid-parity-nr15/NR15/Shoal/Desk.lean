import NR15.Shoal.Source
import NR15.Shoal.Cabinet
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

structure Desk (τ : Reprice.Task (Ordinary.Name p S) n)
    (z : Cabinet F) (x : Tableau F) (u : Bank.Old F n) (M : (Fin n → F) →ₗ[F] (Fin n → F)) :
    Prop where
  roots : Roots (Recording.label τ) (currentPin n z) (shade n z) (evalAt n z.1.1.1.2)
    (piles n z) u.matrix M
  separate : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z)
  leaf : leafValues n x = leafPrice n z
  side : readColors n x = shade n z
  physical : readable n x = Uncut.change u.matrix M

theorem desk {z' : Cabinet F} (e : Challenge τ A c L J l v d old newer labels b o z x K M)
    (r : (source τ z x old newer P H).State u) (a : Exposed n d z' u) :
    ∃ B, Desk τ z' x u B ∧ Books z (currentPin n z') (piles n z') := by
  obtain ⟨B,h,w⟩ := r.forest
  have k : shade n z' = shade n z := a.equate e.rows
  refine ⟨B,⟨?_,?_,?_,e.side.trans k.symm,w.symm⟩,?_⟩
  · rw [k,a.owner,a.pile,a.price];exact h
  · rw [a.owner,a.pile];exact r.live
  · refine e.leaf.trans ?_
    change leafPrice n z = startPrices (piles n z') (currentPin n z') (evalAt n z'.1.1.1.2)
    rw [a.pile,a.owner,a.price]
    exact r.prices.symm
  rw [a.owner,a.pile]
  exact r.paid


end NR15.Shoal
