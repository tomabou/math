import NR15.Laurel.Law
import NR15.Cedar.Reset
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
variable [NeZero n] {θ : Bool} {I : Set ℕ} {β : Spin.Structure (Fin n)} {X : Tableau F}

open NR15.Cedar
theorem applies (b : Archived a α q x θ t) :
    ∀ k < t.1, Law n (proxy x t) k := by
  obtain ⟨_,_,_,e,_⟩ := b.stored
  intro k d
  exact law (x:=proxy x t) (k:=k) e.taped (by intro i w;omega) (fun _ _ => rfl) (Nat.zero_le _)
    (by rw [Nat.zero_add,← b.length]; exact d)

theorem contains (b : Archived a α q x θ t) :
    (orderTag n t).Span 0 t.1 α.zone := by
  obtain ⟨_,_,_,e,_⟩ := b.stored
  have g := e.taped.span
  rw [Nat.zero_add,← b.length] at g
  exact g

theorem rated (b : Archived a α q x θ t)
    (k : Restitch.Played (orderTag n t) α.zone (leafFees n x)) : Vote.Rated (proxy x t) n := by
  obtain ⟨_,_,_,e,_⟩ := b.stored
  have c : Crop.Slots (Function.Embedding.refl _) (orderTag n t) (Refill.tag (proxy x t) n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,
      fun _ _ _ => rfl⟩
  exact ranked (x:=proxy x t) k c (fun i _ => ⟨i,rfl⟩) (fun _ _ => rfl) (fun _ _ h => h) (legal e b.length)


end NR15.Laurel
