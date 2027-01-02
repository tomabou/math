import NR15.Boat.Change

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


theorem reals {i j : Fin n} (a : Recording.label τ i = Recording.label τ j)
    (v : i ∈ Set.range (Branched.layout τ).leg) : j ∈ Set.range (Branched.layout τ).leg := by
  obtain ⟨⟨k,b⟩,rfl⟩ := v
  have e := congrArg τ.name a.symm
  change τ.name (Recording.label τ j) =
    τ.name (Recording.label τ (τ.place (.inl k,b))) at e
  simp only [Recording.label,Reprice.Task.right,Reprice.Task.snd,Reprice.Task.name,
    Equiv.symm_apply_apply] at e
  refine ⟨(k,(τ.place.symm j).2),?_⟩
  change τ.place (Sum.inl k,(τ.place.symm j).2) = j
  rw [← e,Prod.mk.eta,Equiv.apply_symm_apply]

theorem inside (v : Internal (Recording.label τ) G) :
    Internal (fun i => i ∈ Set.range (Branched.layout τ).leg) G := by
  intro i j b
  exact propext ⟨reals (v i j b),reals (v i j b).symm⟩

theorem cleared (C : Matrix (Fin n) (Fin n) F) :
    Logbook.cut (fun _ => 0) C = C := by
  ext i j; simp [Logbook.cut]


end NR15.Boat
