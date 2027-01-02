import NR15.Reed.Equal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce NR53.Branched.Reduce.Peel

theorem removal {ys : List (Slip F (Fin n))} (x : Tableau F)
    (a : Reel.Orderly n f) (b : Reel.Orderly n (removed n x f).2)
    (af : Shape n f) (ag : Shape n (removed n x f).2)
    (u : Mast.Plain ys) (p : Stack n f ys) (z : Separate n f μ) :
    Reel.uncharged f μ f.1 = Reel.uncharged (removed n x f).2 μ (removed n x f).2.1 := by
  have t : Partners id (twos (Spin.Fold.fold ys)) := by rw [u.compact.empty];simp [Partners]
  have l := Reduce.stack p.2 p.1
  have m : Stack n (removed n x f).2 (broad (Spin.Fold.fold ys)) :=
    (Reduce.Peel.gather (π:=fun i => x.2 i.val) l t (p₀:=x.2) (fun _ => rfl)).1
  rw [u.compact.clear] at m
  exact equal a b af ag (fun _ d w => Pine.compare ag af m p (Pine.pure z p.2) d w)
    (fun _ d w => Pine.compare af ag p m (Pine.pure z p.2).symm d w)


end NR15.Reed
