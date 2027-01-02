import NR15.Boat.Change
import NR15.Root.HiGraft
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boat

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR53.Skew Wedge Wedge.Spin Phys Front Branched
open NR15.Root.High NR15.Log NR15.Flag.Aux
open NR53.Phys.Reader NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n d p r k m l w : ℕ} [NeZero n]
  {i j : Fin n} {G A C D : Matrix (Fin n) (Fin n) F} {c : Mem F} {op : Sparse.Diagonal F}
  {Z : ℕ → Fin n → F} {π : Table F} {X : Set (Fin n)}
  {S : Selection r} {t : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) n}
  {x : Tableau F} {f : Replace.Packet F} {z : Cabinet F}


open NR53.Branched.Refill NR53.Branched.Restart NR15.Root.High.Logbook NR53.Phase
variable {R : Restart.Request F} {c₁ : Postorder.Split.Table} {h : ℕ}
  {A : Mat F r p} {π : Fin p → ℤ} {J : Selection p} {L : Prices r h} {l : Ordinary.Answer}

theorem label (u : IdentityAt τ R) (e : SortedAt n d R) :
    Names (Branched.layout τ) (refolded (copy R) c₁).2.1 :=
  (u.names e (μ:=Recording.label τ) (fun _ _ v => v)).leg

theorem clear (u : IdentityAt τ R) (e : SortedAt n d R)
    (g : Rebuilt A π L J S l (refolded (copy R) c₁)) :
    ∀ i ∈ Set.range (Branched.layout τ).leg, (refolded (copy R) c₁).2.2 i.val = 0 := by
  obtain ⟨m,ν,_,_,_,_,_,r⟩ := g
  have v := r.size.symm.trans (e.rates (c₁:=c₁)).1
  subst m
  have z := ((u.names e (μ:=Recording.label τ) (fun _ _ v => v)).post r).1
  intro i j
  have t : i ∈ realm ν := z ▸ (show i ∈ realm τ from j)
  exact (r.marks i).trans (ite_eq_right (real_active ν t))


end NR15.Boat
